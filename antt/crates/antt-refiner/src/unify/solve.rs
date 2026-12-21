// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank at a pattern takes the other side (s5 §5.3, conditions 1 to 5).

use super::scan;
use super::{C, Spine, UNDER_FACE, record, word};
use super::{Compared, Problem};
use crate::El;
use crate::told;
use crate::wait::{On, Role, Stage};
use antt_tree::finding::Blocked;
use antt_tree::finding::parts::{Solvers, Sortless};
use antt_tree::made::Doing;
use antt_values::conv::{self, Answer, Conv, Judgment, Said};
use antt_values::hash::Set;
use antt_values::view::{Sort, within};
use antt_values::{
    At, Binder, BlankId, Cx, Entry, FIELDS, Kind, Level, Machine, Nested, Node, PatternStep, Ren,
    Stop, Tag, Tm, Val, View, Way,
};

pub enum Tried {
    Said(Said),
    Waits(u8),
    Refused(Solvers),
}

fn waits(why: Blocked) -> Tried {
    Tried::Waits(word(why))
}

/// The inverse of a spine.
pub struct Inverse {
    pub ren: Ren,
    /// variables in hand that have no place of their own
    pub repeated: Vec<u32>,
    /// the places at which they stand
    places: Vec<u32>,
    /// variables that have lost their places for what their types name, with these places, in this context
    resting: (Vec<(u32, u32)>, Cx),
}

impl Inverse {
    /// The variable is repeated, and gets no place back.
    pub fn has_no_place_for(&self, l: u32) -> bool {
        self.repeated.contains(&l) && self.resting.0.iter().all(|it| it.0 != l)
    }

    /// The variable has no place of its own, but it or a field of it stands in the spine.
    pub fn sees_some_of(&self, l: u32) -> bool {
        self.repeated.contains(&l)
            || self
                .ren
                .nested
                .as_deref()
                .is_some_and(|n| n.contains_key(l))
    }
}

/// Expected type of a spine entry at destination place `to` (`< own.depth` placed, `>= own.depth` applied).
fn expected_entry_ty(c: &mut Machine, spine: &Spine, own: Cx, to: u32) -> Val {
    if to < own.depth {
        return c.type_of_place(spine.head, to);
    }
    let mut left = (to - own.depth) as usize;
    for &frame in &spine.frames[..spine.applied] {
        let args = c.parts(frame).from(1);
        if left < args.len() {
            if c.kind(frame) == Kind::App {
                let fn_ty = c.type_of(c.part(frame, 0));
                if fn_ty != Val::NONE {
                    return c.along(fn_ty, args.to(left), true);
                }
            }
            return Val::NONE;
        }
        left -= args.len();
    }
    Val::NONE
}

/// Invert source levels in `solvable..cod`, under lambda binders in `cod..param`.
/// The term on the right lives at depth `base` and starts at destination level `place`.
#[derive(Clone, Copy)]
struct InvertAt {
    solvable: u32,
    cod: u32,
    param: u32,
    base: u32,
    place: u32,
}

/// Target for nested pattern bindings: top-level `invert` writes directly into `Ren`, while
/// recursive `App`-argument inversions write into a fresh local `Nested`.
enum Sink<'a> {
    Top {
        ren: &'a mut Ren,
        own: Cx,
        repeated: &'a mut Vec<u32>,
        places: &'a mut Vec<u32>,
    },
    Local(&'a mut Nested),
}

impl Sink<'_> {
    fn record(
        &mut self,
        c: &mut Machine,
        l: u32,
        binder: u32,
        dst: u32,
        path: &[PatternStep],
        place: u32,
        tm: Tm,
    ) -> Result<(), u8> {
        let mut local = Vec::new();
        let (nested, previous, collided) = match self {
            Sink::Top {
                ren, own, places, ..
            } => {
                if l < ren.prefix {
                    if c.entry_at(*own, l) != Entry::Var {
                        return Err(word(Blocked::NotAPattern));
                    }
                    lower(c, ren, *own, l);
                }
                let previous = ren
                    .extra
                    .take_for_binder(l, binder)
                    .ok_or_else(|| word(Blocked::NotAPattern))?;
                (ren.nested_mut(), previous, &mut **places)
            }
            Sink::Local(nested) => (&mut **nested, None, &mut local),
        };
        let root = nested
            .root(l, binder)
            .ok_or_else(|| word(Blocked::NotAPattern))?;
        if let Some(first) = previous {
            let var = c.out().var(dst - 1 - first);
            nested.insert(c.terms, root, &[], first, var, collided);
        }
        if nested.insert(c.terms, root, path, place, tm, collided) {
            match self {
                Sink::Top { repeated, .. } => repeated.push(l),
                Sink::Local(_) => return Err(word(Blocked::NestedNonLinear)),
            }
        }
        Ok(())
    }
}

/// Zero-allocation pre-check of an `App`/`Proj` spine's head variable.
/// Fails immediately (before allocating or computing argument types) if the head is not a
/// variable in `d.solvable..d.cod`.
fn check_spine_head(c: &mut Machine, mut cur: Val, d: InvertAt) -> Result<(Val, u32), u8> {
    let head_l = loop {
        cur = c.open(cur);
        match c.view(cur) {
            View::App(below, _) | View::Proj(below, _) => cur = below,
            View::Var(l) => break l,
            view => {
                if let Some(b) = c.blocker(cur) {
                    c.note(conv::On::Blank(b));
                }
                return Err(word(if matches!(view, View::Star) {
                    Blocked::NotInvertible
                } else {
                    Blocked::NotAPattern
                }));
            }
        }
    };
    if head_l < d.solvable {
        return Err(word(if d.solvable < d.cod {
            Blocked::CapturedInPattern
        } else {
            Blocked::NotAPattern
        }));
    }
    if head_l >= d.cod {
        return Err(word(if d.cod < d.param {
            Blocked::BoundHeadInPattern
        } else {
            Blocked::NotAPattern
        }));
    }
    Ok((cur, head_l))
}

/// Kovács & Bocquet nested pattern inversion (WITS 2023).
/// Inverts `v` (of expected type `ty`, or `Val::NONE`) against `rhs` (a `Tm` at depth `d.base`),
/// recording partial values for variables in `d.solvable..d.cod` into `sink`.
fn invert_val(
    c: &mut Machine,
    sink: &mut Sink<'_>,
    stage: Stage,
    d: InvertAt,
    v: Val,
    ty: Val,
    rhs: Tm,
) -> Result<(), u8> {
    c.deeper();
    let v = as_an_entry(c, v, stage);
    match c.view(v) {
        View::Rec(labels, fields) => {
            if fields.is_empty() {
                return Ok(());
            }
            let ty = if ty != Val::NONE {
                c.force(ty)
            } else {
                Val::NONE
            };
            let typed = matches!(c.kind_of(ty), Some(Kind::RecTy | Kind::Record));
            if !typed
                && ty != Val::NONE
                && let Some(b) = c.blocker(ty)
            {
                c.note(conv::On::Blank(b));
            }
            for (k, field_val) in fields.iter().enumerate() {
                let label = c.terms.labels(labels)[k];
                let field_ty = if typed {
                    c.entry_type(ty, FIELDS, k, |_, j| fields.get(j))
                } else {
                    Val::NONE
                };
                let field_rhs = c.out().mk(Node::Proj(rhs, label));
                invert_val(c, sink, stage, d, field_val, field_ty, field_rhs)?;
            }
            Ok(())
        }
        View::Lam(Binder::Term, _) => {
            let ty = if ty != Val::NONE {
                c.force(ty)
            } else {
                Val::NONE
            };
            let dom = if ty.tag() == Tag::Pi {
                let dom = c.pi_dom(ty);
                let dom = c.force(dom);
                if c.kind_of(dom) == Some(Kind::ProofSort)
                    || dom == Val::INTERVAL
                    || dom == Val::COF_SORT
                {
                    return Err(word(Blocked::NotAPattern));
                }
                dom
            } else {
                if ty != Val::NONE
                    && let Some(b) = c.blocker(ty)
                {
                    c.note(conv::On::Blank(b));
                }
                Val::NONE
            };
            let x = c.fresh_var(d.param, dom);
            let cod_ty = if ty.tag() == Tag::Pi {
                c.pi_cod(ty, x)
            } else {
                Val::NONE
            };
            let body = c.app(v, x);
            let shifted = c.shift(rhs, 1);
            let v0 = c.out().var(0);
            let body_rhs = c.out().mk(Node::App(shifted, &[v0]));
            let next_d = InvertAt {
                param: d.param + 1,
                base: d.base + 1,
                ..d
            };
            invert_val(c, sink, stage, next_d, body, cod_ty, body_rhs)
        }
        View::Var(_) | View::App(..) | View::Proj(..) => {
            let (head_val, head_l) = check_spine_head(c, v, d)?;
            let mut steps = Vec::new();
            let mut cur = v;
            while cur != head_val {
                cur = c.open(cur);
                match c.view(cur) {
                    View::App(below, args) => {
                        let fn_ty = c.type_of(below);
                        for k in (0..args.len()).rev() {
                            let arg = args.get(k);
                            let arg_entry = as_an_entry(c, arg, stage);
                            if arg_entry == Val::STAR {
                                return Err(word(Blocked::NotInvertible));
                            }
                            if matches!(c.view(arg_entry), View::Dim(_) | View::CofVar(_)) {
                                return Err(word(Blocked::NotAPattern));
                            }
                            if d.cod == d.param
                                && !matches!(
                                    c.view(arg_entry),
                                    View::Rec(..) | View::Lam(Binder::Term, _)
                                )
                            {
                                if let Some(b) = c.blocker(arg_entry) {
                                    c.note(conv::On::Blank(b));
                                }
                                return Err(word(Blocked::NotAPattern));
                            }
                            let arg_ty = if fn_ty != Val::NONE
                                && matches!(
                                    c.view(arg_entry),
                                    View::Rec(..) | View::Lam(Binder::Term, _)
                                ) {
                                c.along(fn_ty, args.to(k), true)
                            } else {
                                Val::NONE
                            };
                            steps.push(PatternStep::App(arg_entry, arg_ty));
                        }
                        cur = below;
                    }
                    View::Proj(below, label) => {
                        let rec_ty = c.type_of(below);
                        let rec_ty = if rec_ty != Val::NONE {
                            c.force(rec_ty)
                        } else {
                            Val::NONE
                        };
                        if !matches!(c.kind_of(rec_ty), Some(Kind::RecTy | Kind::Record)) {
                            if rec_ty != Val::NONE
                                && let Some(b) = c.blocker(rec_ty)
                            {
                                c.note(conv::On::Blank(b));
                            }
                            return Err(word(Blocked::NotAPattern));
                        }
                        let labels = c.labels(rec_ty);
                        let Some(pos) = c.terms.labels(labels).iter().position(|&lb| lb == label)
                        else {
                            return Err(word(Blocked::NotAPattern));
                        };
                        steps.push(PatternStep::Proj(labels, pos));
                        cur = below;
                    }
                    _ => break,
                }
            }
            steps.reverse();
            let outer_lams = d.param - d.cod;
            let base_outer = d.base - outer_lams;
            let num_apps = steps
                .iter()
                .filter(|s| matches!(s, PatternStep::App(..)))
                .count() as u32;
            let child_base = base_outer + num_apps;
            let body_inv = if num_apps == 0 && outer_lams == 0 {
                rhs
            } else {
                let mut local_nested = Nested::default();
                let mut child_d = InvertAt {
                    solvable: d.cod,
                    cod: d.param,
                    param: d.param,
                    base: child_base,
                    place: base_outer,
                };
                for step in &steps {
                    if let PatternStep::App(arg_val, arg_ty) = *step {
                        let arg_rhs = c.out().var(child_base - 1 - child_d.place);
                        invert_val(
                            c,
                            &mut Sink::Local(&mut local_nested),
                            stage,
                            child_d,
                            arg_val,
                            arg_ty,
                            arg_rhs,
                        )?;
                        child_d.place += 1;
                    }
                }
                if outer_lams == 0 {
                    c.shift(rhs, num_apps)
                } else {
                    let mut repl = Vec::with_capacity(outer_lams as usize);
                    for k in 0..outer_lams {
                        let Some((pv, _)) = local_nested.get(d.cod + k) else {
                            return Err(word(Blocked::UnusedPatternBinder));
                        };
                        let Some(tm) =
                            c.instantiate_pval(&local_nested, pv, child_base, &[], child_base)
                        else {
                            return Err(word(Blocked::PartialPatternBinder));
                        };
                        repl.push(Some(tm));
                    }
                    c.moved_by(rhs, [d.base, child_base, base_outer], &|_, l| {
                        repl[(l - base_outer) as usize]
                    })
                    .expect("pattern binder substitution")
                }
            };
            sink.record(
                c,
                head_l,
                c.binder_of(head_val),
                base_outer,
                &steps,
                d.place,
                body_inv,
            )
        }
        view => {
            if let Some(b) = c.blocker(v) {
                c.note(conv::On::Blank(b));
            }
            Err(word(if matches!(view, View::Star) {
                Blocked::NotInvertible
            } else {
                Blocked::NotAPattern
            }))
        }
    }
}

/// What the applications apply to, each with the node that abstracts it.
fn arguments(m: &Machine, spine: &Spine) -> Vec<(Val, bool)> {
    let each = |&f: &Val| {
        m.parts(f)
            .from(1)
            .iter()
            .map(move |x| (x, m.kind(f) == Kind::ExtApp))
    };
    spine.frames[..spine.applied]
        .iter()
        .flat_map(each)
        .collect()
}

/// What stands at a place of a spine, as far as it is computed to tell whether it is a variable.
pub fn as_an_entry(c: &mut Machine, x: Val, stage: Stage) -> Val {
    c.meter.probe();
    let x = c.open(x);
    let x = if stage > Stage::Walk {
        c.force(x)
    } else {
        c.a_few_steps(x)
    };
    short(c, x, stage)
}

/// Of `λ x̄. f x̄`: f.
fn short(c: &mut Machine, v: Val, stage: Stage) -> Val {
    let View::Lam(..) = c.view(v) else { return v };
    let (terms, (k, body)) = (c.terms, c.terms.lams(c.text_in(v)));
    match terms.app(body) {
        Some((f, args))
            if (args.iter().map(|&a| terms.var(a))).eq((0..k).rev().map(Some))
                && !terms.mentions(f, 0, k) =>
        {
            let f = c.eval_with(c.scope_of(v), &vec![Val::STAR; k as usize], f);
            as_an_entry(c, f, stage)
        }
        _ => v,
    }
}

/// Err: why the spine is no pattern. What may change that is noted.
pub fn invert(c: &mut Machine, spine: &Spine, depth: u32, stage: Stage) -> Result<Inverse, u8> {
    let (own, at) = (c.row(spine.id).cx, c.place_of(spine.head));
    if at.lv != own.env.lv {
        return Err(word(Blocked::UnfoldedSince));
    }
    let shared = c.count(c.common(own.env.list, at.list));
    // (past the depth in hand what is shared is lets and proofs, and the reading binds its own variables)
    let prefix = shared.min(depth);
    let applied = arguments(c, spine);
    let mut ren = Ren::bare(own);
    (ren.env, ren.prefix, ren.occurs, ren.bars) =
        (at.list, prefix, Some(spine.id), Some(Vec::new()));
    (ren.src, ren.dst, ren.stamp) = (depth, own.depth + applied.len() as u32, c.stamp());
    let (mut repeated, mut places) = (Vec::new(), Vec::new());
    let placed = c.placed(spine.id, at.list, prefix);
    let entries = c.entries_at(own, placed.iter().map(|it| it.0));
    let all = (placed.into_iter()).chain((own.depth..).zip(applied.iter().map(|it| it.0)));
    for ((to, x), entry) in all.zip(entries.into_iter().chain(std::iter::repeat(Entry::Var))) {
        if !binds(entry) {
            continue;
        }
        let x = as_an_entry(c, x, stage);
        match c.view(x) {
            View::Var(l) | View::Dim(l) | View::CofVar(l) => {
                // (where the blank's context has a let, another context has this variable)
                if l < ren.prefix && !binds(c.entry_at(own, l)) {
                    lower(c, &mut ren, own, l);
                }
                if ren.nested.is_some()
                    && x.tag() == Tag::Var
                    && l >= ren.prefix
                    && ren.nested.as_deref().is_some_and(|n| n.contains_key(l))
                {
                    let dst = ren.dst;
                    let tm = c.out().var(dst - 1 - to);
                    Sink::Top {
                        ren: &mut ren,
                        own,
                        repeated: &mut repeated,
                        places: &mut places,
                    }
                    .record(c, l, c.binder_of(x), dst, &[], to, tm)?;
                    continue;
                }
                let first = if l < ren.prefix {
                    Some(l)
                } else {
                    c.send(&mut ren, x, to)
                };
                if let Some(first) = first {
                    if x.tag() != Tag::Var {
                        return Err(if to < own.depth {
                            UNDER_FACE
                        } else {
                            word(Blocked::NonLinear)
                        });
                    }
                    repeated.push(l);
                    places.extend([first, to]);
                }
            }
            _ if entry != Entry::Var => return Err(UNDER_FACE),
            View::Rec(_, fields) if fields.is_empty() => continue,
            view
            @ (View::Rec(..) | View::Lam(Binder::Term, _) | View::App(..) | View::Proj(..)) => {
                let ty = if matches!(view, View::Rec(..) | View::Lam(Binder::Term, _)) {
                    expected_entry_ty(c, spine, own, to)
                } else {
                    Val::NONE
                };
                let dst = ren.dst;
                let rhs = c.out().var(dst - 1 - to);
                let mut sink = Sink::Top {
                    ren: &mut ren,
                    own,
                    repeated: &mut repeated,
                    places: &mut places,
                };
                invert_val(
                    c,
                    &mut sink,
                    stage,
                    InvertAt {
                        solvable: 0,
                        cod: depth,
                        param: depth,
                        base: dst,
                        place: to,
                    },
                    x,
                    ty,
                    rhs,
                )?;
            }
            view => {
                if let Some(b) = c.blocker(x) {
                    c.note(conv::On::Blank(b));
                }
                let proof = matches!(view, View::Star);
                return Err(word(if proof {
                    Blocked::NotInvertible
                } else {
                    Blocked::NotAPattern
                }));
            }
        }
    }
    if !places.is_empty() {
        if places.iter().any(|&to| to >= own.depth) && stage < Stage::Last {
            return Err(word(Blocked::NonLinear));
        }
        places.sort_unstable();
        places.dedup();
        let dropped = without(c, &mut ren, own, &places);
        repeated.extend(dropped);
    }
    if ren.nested.as_deref().is_some_and(Nested::is_empty) {
        ren.nested = None;
    }
    Ok(Inverse {
        ren,
        repeated,
        places,
        resting: (Vec::new(), own),
    })
}

/// The blank stands at variables, of which one is repeated.
pub fn repeats(m: &mut Machine, spine: &Spine, depth: u32) -> bool {
    let found = invert(m, spine, depth, Stage::Walk);
    found.map_or_else(
        |why| why == word(Blocked::NonLinear),
        |it| !it.repeated.is_empty(),
    )
}

/// The blank stands at distinct variables (plus any contractible 0-field records skipped by `invert`).
pub fn at_variables(m: &mut Machine, v: Val, depth: u32) -> bool {
    let spine = Spine::of(m, v).expect("a blank");
    invert(m, &spine, depth, Stage::Horizon)
        .is_ok_and(|it| it.repeated.is_empty() && !it.ren.has_nested())
}

fn binds(entry: Entry) -> bool {
    matches!(entry, Entry::Var | Entry::Dim | Entry::Cof)
}

/// The levels from `to` on are listed one by one.
fn lower(m: &Machine, ren: &mut Ren, own: Cx, to: u32) {
    let bound = m
        .bound_from(m.outer(own, ren.prefix.min(own.depth)), to)
        .into_iter();
    for l in bound.filter(|&l| binds(m.entry_at(own, l))) {
        if m.entry_at(own, l) == Entry::Var {
            let v = m.at_level(own.env, l);
            if matches!(m.view(v), View::Var(k) if k == l) {
                m.send(ren, v, l);
                continue;
            }
        }
        ren.extra.level(l, l);
    }
    ren.prefix = ren.prefix.min(to);
}

/// Nothing goes to these places, which ascend. Returns any nested variable levels whose
/// partial value lost a leaf.
fn without(m: &mut Machine, ren: &mut Ren, own: Cx, places: &[u32]) -> Vec<u32> {
    lower(m, ren, own, places[0]);
    ren.extra.retain(|to| places.binary_search(&to).is_err());
    let mut dropped = Vec::new();
    if let Some(nested) = ren.nested.as_deref_mut() {
        nested.drop_all_places(places, &mut dropped);
    }
    ren.stamp = m.stamp();
    dropped
}

/// The renaming of `cx` that lacks these levels, which ascend. `named` is asked of each later variable whose type names one of them:
/// none, the levels cannot go; true, it goes too; false, it stays.
fn lacking(
    m: &mut Machine,
    cx: Cx,
    levels: &mut Vec<u32>,
    mut named: impl FnMut(&mut Machine, &mut Ren, u32) -> Option<bool>,
) -> Option<Ren> {
    let mut ren = Ren::own(cx);
    without(m, &mut ren, cx, levels);
    for l in m.bound_from(cx, levels[0] + 1) {
        let Err(at) = levels.binary_search(&l) else {
            continue;
        };
        if m.entry_at(cx, l) == Entry::Var
            && m.offends(&ren, m.type_at(cx, l), cx.depth)
            && named(m, &mut ren, l)?
        {
            levels.insert(at, l);
            without(m, &mut ren, cx, &[l]);
        }
    }
    Some(ren)
}

/// The type does not convert with itself at new variables for those of these levels.
fn rests_on(m: &mut Machine, cx: Cx, ty: Val, levels: &[u32]) -> bool {
    let new = |(&l, to): (&u32, u32)| [l, to].map(|l| m.var(l as usize, Val::NONE)).into();
    let by = Vec::from_iter(levels.iter().zip(cx.depth..).map(new));
    let copy = m.replaced(ty, &by);
    !m.by_spelling(|m| m.conv_ty(cx.depth as usize + by.len(), ty, copy))
}

/// Drops these levels from an open blank, if its type allows; last of all, as it reads with calls opened.
pub fn prune(el: &mut El, id: BlankId, levels: Vec<u32>) -> bool {
    let began = el.m.meter.steps();
    let pruned = cut(el, id, levels);
    el.did(Doing::Cutting, Some(id), began, None);
    pruned
}

fn cut(el: &mut El, id: BlankId, mut levels: Vec<u32>) -> bool {
    let (cx, ty, last) = (el.m.row(id).cx, el.m.row(id).ty, el.stage() >= Stage::Last);
    levels.retain(|&l| l < cx.depth && el.m.entry_at(cx, l) != Entry::Dead);
    if levels.is_empty() {
        return true;
    }
    let opened = |m: &mut Machine, ren: &mut Ren, v| {
        (ren.opens, ren.opens_all, ren.stamp) = (last, last, m.stamp());
        *m.openings() = u32::MAX;
        m.read(ren, v).ok()
    };
    let kept = |m: &mut Machine, ren: &mut Ren, l| opened(m, ren, m.type_at(cx, l)).map(|_| false);
    let Some(mut ren) = lacking(el.m, cx, &mut levels, kept) else {
        return false;
    };
    if el.m.offends(&ren, ty, cx.depth) {
        let Some(read) = opened(el.m, &mut ren, ty) else {
            return false;
        };
        el.m.retype(id, At { tm: read, cx });
    }
    el.m.prune(id, &levels);
    true
}

/// The places of repeated variables go, if the blank's type allows; last of all, with what rests on them.
fn unrepeated(c: &mut C, id: BlankId, inverse: &mut Inverse) -> Option<()> {
    let (own, last) = (c.row(id).cx, c.host.stage() >= Stage::Last);
    let (cx, ty) = extended(c, id, (inverse.ren.dst - own.depth) as usize)?;
    let mut resting = Vec::new();
    let ren = lacking(c, cx, &mut inverse.places, |m, ren, l| {
        let named = m.read(ren, m.type_at(cx, l)).is_err();
        resting.extend(named.then_some(l));
        (last || !named).then_some(named)
    })?;
    (c.read(&ren, ty).is_ok() || last && !rests_on(c, cx, ty, &inverse.places)).then_some(())?;
    let gone = (inverse.ren.extra.sorted().into_iter()).filter(|it| resting.contains(&it.1));
    inverse.resting = (gone.collect(), cx);
    (inverse.repeated).extend(inverse.resting.0.iter().map(|it| it.0));
    let dropped = without(c, &mut inverse.ren, own, &inverse.places);
    inverse.repeated.extend(dropped);
    Some(())
}

/// The variable that offends has lost its place for its type, which rests on nothing that goes.
fn gets_its_place(c: &mut C, inverse: &mut Inverse, stop: Stop) -> bool {
    let x = c.path(stop).last().expect("it");
    let (View::Var(l), cx) = (c.view(x), inverse.resting.1) else {
        return false;
    };
    let Some(k) = inverse.resting.0.iter().position(|it| it.0 == l) else {
        return false;
    };
    let (to, mut others) = (inverse.resting.0.swap_remove(k).1, inverse.places.clone());
    others.retain(|&it| it != to);
    let ty = c.type_at(cx, to);
    !rests_on(c, cx, ty, &others) && {
        inverse.repeated.retain(|&it| it != l);
        c.send(&mut inverse.ren, x, to);
        (inverse.places, inverse.ren.stamp) = (others, c.stamp());
        true
    }
}

/// `prune` of all levels from this one on.
fn prune_from(el: &mut El, id: BlankId, level: u32) -> bool {
    let (cx, ty, last) = (el.m.row(id).cx, el.m.row(id).ty, el.stage() >= Stage::Last);
    let mut ren = Ren::own(cx);
    (ren.prefix, ren.opens, ren.opens_all, ren.stamp) = (level, last, last, el.m.stamp());
    if level >= cx.depth {
        return true;
    }
    if el.m.offends(&ren, ty, cx.depth) {
        *el.m.openings() = u32::MAX;
        let Ok(read) = el.m.read(&ren, ty) else {
            return false;
        };
        el.m.retype(id, At { tm: read, cx });
    }
    el.m.prune_from(id, level);
    true
}

/// Two values of one blank, at variables: it cannot read the places at which they differ.
pub fn intersect(c: &mut C, j: Judgment) -> bool {
    let (id, depth) = (BlankId(c.aux(j.a)), j.cx.depth);
    let (own, [x, y]) = (c.row(id).cx, [j.a, j.b].map(|v| c.place_of(v).list));
    let from = c.count(c.common(x, y));
    let both = c
        .entries_from(x, from)
        .into_iter()
        .zip(c.entries_from(y, from));
    let mut apart = Vec::new();
    if !at_variables(c, j.a, depth) || !at_variables(c, j.b, depth) {
        return false;
    }
    for ((p, q), l) in both.zip(from..own.depth) {
        let (entry, [p, q]) = (
            c.entry_at(own, l),
            [p, q].map(|v| as_an_entry(c, v, Stage::Horizon)),
        );
        match entry {
            _ if p == q => {}
            Entry::Var if p.tag() != Tag::Var || q.tag() != Tag::Var => return false,
            Entry::Var if c.aux(p) != c.aux(q) => apart.push(l),
            Entry::Var if c.binder_of(p) != c.binder_of(q) => return false,
            Entry::Dim | Entry::Cof if p != q => return false,
            _ => {}
        }
    }
    let read = (c.type_of_pair(j)).is_none_or(|ty| c.is_read(depth, ty) == conv::Reads::Yes);
    let pruned = read && !apart.is_empty() && prune(c.host, id, apart);
    if pruned {
        c.host.note_narrowed(id, None);
    }
    pruned
}

/// The context of the blank with a variable for each argument, and the type there.
pub fn extended(m: &mut Machine, id: BlankId, mut args: usize) -> Option<(Cx, Val)> {
    let (mut cx, mut ty) = (m.row(id).cx, m.row(id).ty);
    while args > 0 {
        ty = m.force(ty);
        match m.view(ty) {
            View::Pi(..) => {
                let (dom, x);
                dom = m.pi_dom(ty);
                (cx, x) = m.assume(cx, dom);
                (ty, args) = (m.pi_cod(ty, x), args - 1);
            }
            View::Ext(n, ..) => {
                let dims = Vec::from_iter((cx.depth..cx.depth + n).map(Val::dim));
                (0..n).for_each(|_| cx = m.assume(cx, Val::INTERVAL).0);
                let dims = m.run_of(&dims);
                (ty, args) = (m.family(ty, dims), args.checked_sub(n as usize)?);
            }
            _ => return None,
        }
    }
    Some((cx, ty))
}

/// `spine ≡ other`, of which the first is as the comparison met it.
pub fn solve(c: &mut C, j: Judgment, spine: &Spine, both: [Val; 2]) -> Tried {
    let (began, mut found) = (c.meter.steps(), None);
    let tried = solve_by_reading(c, j, spine, both, &mut found);
    (c.host).did(Doing::ReadingBack, Some(spine.id), began, found);
    tried
}

fn solve_by_reading(
    c: &mut C,
    j: Judgment,
    spine: &Spine,
    both: [Val; 2],
    made: &mut Option<Tm>,
) -> Tried {
    let [met, now] = both.map(|v| c.host.as_a_solution(v));
    if now != both[1] && c.blocker(now).is_some() {
        return Tried::Said(Said::Again(spine.applied(), now));
    }
    let (id, flex, depth) = (spine.id, spine.applied(), j.cx.depth);
    let stage = c.host.stage();
    c.forget_renamings();
    let mut inverse = match invert(c, spine, depth, stage) {
        Ok(it) => it,
        Err(why) => return one_element(c, j, spine).unwrap_or(Tried::Waits(why)),
    };
    if !inverse.places.is_empty() && unrepeated(c, id, &mut inverse).is_none() {
        return waits(Blocked::PruningTypeIllFormed);
    }
    if let Some(tried) = on_its_faces(c, j, spine, now) {
        return tried;
    }
    let ty = c.type_of(flex);
    c.guards_met();
    let ends = c.ends_read();
    let (mut again, since) = (false, c.meter.steps());
    let folded = [met, now]
        .into_iter()
        .find_map(|v| Some((v, c.read_at(&inverse.ren, v, ty, depth).ok()?)));
    let (mut other, mut term) = match folded {
        Some((v, t)) => (v, t),
        None => match opened(c, j, spine, &mut inverse, now, &mut again) {
            Ok(t) => (Val::NONE, t),
            Err(tried) => return tried,
        },
    };
    let mut guards = c.guards_met();
    while !guards.is_empty() {
        // (what was found out of the way stays so)
        let mut seen = Default::default();
        guards.retain(|&g| {
            let is = in_the_way(c.host, g, id, &mut seen);
            is.then(|| seen = Default::default()).is_some()
        });
        if let Some(&g) = guards.first() {
            // (what is being run may let it through before anything has to be opened)
            let under_way = guards.iter().any(|&g| c.host.waits_for(g).is_none());
            let ren = &mut inverse.ren;
            ren.bars.as_mut().expect("bars").append(&mut guards);
            let opened = (j.cx.late || !under_way).then(|| opening(c, j, ren, [now, ty]));
            let Some(Ok(t)) = opened.flatten() else {
                c.note(conv::On::Blank(g));
                return waits(Blocked::TermWaits);
            };
            (other, term, guards) = (Val::NONE, t, c.guards_met());
        }
    }
    // (where faces may come to hold, a blank is what its type says there)
    let cube = |&(x, _): &(Val, bool)| matches!(c.view(x), View::Dim(_) | View::CofVar(_));
    if c.cube_levels(c.row(id).cx).next().is_some() || arguments(c, spine).iter().any(cube) {
        let (mut todo, mut seen) = (Vec::new(), Set::default());
        c.open_blanks_of(term, &mut todo);
        while let Some(b) = todo.pop() {
            let named = if seen.insert(b) {
                named_on_its_faces(c, b)
            } else {
                Vec::new()
            };
            if named.contains(&id) {
                c.note(conv::On::Blank(b));
                return waits(Blocked::Occurs);
            }
            todo.extend(named);
        }
    }
    let (ty, mut owed, levels) = (c.force(ty), None, c.open_blanks()[1] > 0);
    if (levels || j.types())
        && let Some((depth, v, l)) = at_its_end(c, depth, ty, now)
    {
        let began = c.meter.steps();
        let lies = lies_in(c.host, id, depth, v, l);
        c.host.did(Doing::Universe, Some(id), began, None);
        match lies {
            Ok(on) => owed = on,
            Err(why) => return refuse(c, why),
        }
    }
    let mut open = Vec::new();
    if levels && !j.types() && now.neutral() {
        c.every_open(ty, &mut Default::default(), &mut open);
    }
    if open.iter().any(Result::is_err) {
        let (theirs, before) = (c.type_of(now), c.moves());
        match theirs
            .some()
            .map(|theirs| c.premise(j.cx, Val::NONE, ty, theirs))
        {
            Some(Answer::Differs) => return Tried::Said(Said::Is(false)),
            Some(Answer::Waits) => return waits(Blocked::TypeNotKnown),
            _ if c.moves() != before => return Tried::Said(Said::Again(j.met[0], j.met[1])),
            _ => {}
        }
    }
    c.was_written(id, since);
    let own = inverse.ren.home();
    let here = flex == spine.head && c.place_of(flex) == c.row(id).cx.env;
    if flex == spine.head {
        term = c.shortened(term);
    }
    term = c.as_found(own, term, if here { ty } else { Val::NONE });
    let found = term;
    term = c.host.helpers_written_out(term);
    let here = here && term == found;
    // (the reading may have computed away what the value still holds: a variable, or a solution that names the blank)
    // (or have found at the end of a path a blank that the value does not name)
    let here = here && other != Val::NONE && ends == c.ends_read();
    let here = here && (!other.meta() || c.may_be_kept(&inverse.ren, other));
    if here && !inverse.ren.has_nested() && !c.offends(&inverse.ren, other, depth) {
        c.solve(id, other, Some(At { tm: term, cx: own }));
    } else {
        let x = c.name("x");
        for (arg, path) in arguments(c, spine).into_iter().rev() {
            let arg = c.force(arg);
            term = match c.view(arg) {
                _ if path => c.out().named(Node::ExtLam(term), &[x]),
                View::Dim(_) => c.out().lam(x, Binder::Dim, term),
                View::CofVar(_) => c.out().lam(x, Binder::Cof, term),
                _ => c.out().lam(x, Binder::Term, term),
            };
        }
        c.solve_by(id, At { tm: term, cx: own });
    }
    *made = Some(term);
    if !again {
        let (at, text) = (c.type_of_pair(j).unwrap_or(Val::NONE), [term]);
        c.audit_opened("a solved pair", depth, at, |_| [flex, now], &text);
        if flex != c.row(id).own_value() {
            c.hold(antt_values::hold::Held::Solved(depth, [flex, now, at]));
        }
    }
    record::contract_above(c.host, id);
    if let Some(on) = owed {
        c.host
            .park(Problem::Sort(id), &[On::Blank(on)], Blocked::TypeNotKnown);
    }
    Tried::Said(if again {
        Said::Again(j.a, j.b)
    } else {
        Said::Is(true)
    })
}

fn refuse(c: &mut C, why: Solvers) -> Tried {
    c.host.unifier.why = Some(Box::new(why));
    Tried::Said(Said::Is(false))
}

/// What is found for the blank, under the variables below `depth`, is to be a type of level `l`. `Ok(Some(b))`: that waits for `b`.
fn lies_in(
    el: &mut El,
    id: BlankId,
    depth: u32,
    v: Val,
    l: Level,
) -> Result<Option<BlankId>, Solvers> {
    let (subject, ty) = (told::blank(id), el.m.row(id).ty);
    let family = el.m.force(ty).as_universe().is_none();
    let found = match (el.m.sort_of(depth, v), el.m.view(v)) {
        (Sort::Open(on), _) => return Ok(on),
        (Sort::Kan(m), _) => {
            let Compared::Differs(_) = el.levels_equal(l, m) else {
                return Ok(None);
            };
            let [wants, has] = [l, m].map(|l| el.show_level(l));
            return Err(Solvers::Universe {
                subject,
                family,
                wants,
                has,
            });
        }
        (_, View::Interval) => Sortless::Interval,
        (_, View::CofSort) => Sortless::Cofibrations,
        (_, View::ProofSort(_)) => Sortless::Proofs,
        _ => Sortless::Pretype,
    };
    Err(Solvers::NoUniverse {
        subject,
        family,
        found,
    })
}

/// Of a family of types: the type at new variables, with the depth there and its level.
fn at_its_end(
    m: &mut Machine,
    mut depth: u32,
    mut ty: Val,
    mut v: Val,
) -> Option<(u32, Val, Level)> {
    loop {
        ty = m.force(ty);
        match m.view(ty) {
            View::Type(l) => return Some((depth, v, l)),
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let (class, x) = m.variable(depth, dom);
                (class != Entry::Proof).then_some(())?;
                (ty, v, depth) = (m.pi_cod(ty, x), m.app(v, x), depth + 1);
            }
            View::Ext(n, ..) => {
                let dims = Vec::from_iter((depth..depth + n).map(Val::dim));
                let run = m.run_of(&dims);
                (ty, v, depth) = (m.family(ty, run), m.ext_at(v, &dims), depth + n);
            }
            _ => return None,
        }
    }
}

/// The universe of a solution, which was not known when it was found.
pub fn owed_universe(el: &mut El, id: BlankId) -> Compared {
    let (row, v) = (el.m.row(id), el.m.solution(id).expect("solved"));
    let Some((depth, v, level)) = at_its_end(el.m, row.cx.depth, row.ty, v) else {
        return Compared::Held;
    };
    match lies_in(el, id, depth, v, level) {
        Ok(None) => Compared::Held,
        Ok(Some(on)) => {
            el.park(Problem::Sort(id), &[On::Blank(on)], Blocked::TypeNotKnown);
            Compared::Waits
        }
        Err(why) => Compared::Differs(Some(Box::new(why))),
    }
}

/// At a type with one element the blank is that element.
fn one_element(c: &mut C, j: Judgment, spine: &Spine) -> Option<Tried> {
    let ty = c.type_of_pair(j)?;
    (c.is_read(j.cx.depth, ty) == conv::Reads::One).then(|| {
        record::give_unit(c.host, spine.id);
        Tried::Said(Said::Is(true))
    })
}

/// A blank that is applied as a path is on each face what its type states there.
fn on_its_faces(c: &mut C, j: Judgment, spine: &Spine, other: Val) -> Option<Tried> {
    let (before, mut waiting) = (c.moves(), false);
    for &frame in spine.frames[..spine.applied]
        .iter()
        .filter(|&&f| c.kind(f) == Kind::ExtApp)
        .collect::<Vec<_>>()
    {
        let (path, dims) = (c.part(frame, 0), c.parts(frame).from(1));
        let ext = c.type_of(path);
        let ext = c.force(ext);
        if c.kind_of(ext) != Some(Kind::Ext) {
            if let Some(on) = c.blocker(ext) {
                c.note(conv::On::Blank(on));
            }
            return Some(waits(Blocked::TypeNotKnown));
        }
        let faces = c.boundary(ext, dims);
        let faces = c.cof_any(faces.iter().step_by(2));
        for s in c.clauses(faces) {
            let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
            let [ty, a, b] = [ty, spine.applied(), other].map(|v| c.subst(v, s));
            match c.premise(j.cx, ty, a, b) {
                Answer::Holds => {}
                Answer::Waits => waiting = true,
                Answer::Differs => {
                    let subject = told::blank(spine.id);
                    return Some(refuse(c, Solvers::OffItsBoundary { subject }));
                }
            }
        }
    }
    match waiting {
        true => Some(waits(Blocked::TypeNotKnown)),
        false => (c.moves() != before).then_some(Tried::Said(Said::Again(j.met[0], j.met[1]))),
    }
}

/// A bare `out` of the blank is on the subtype's face what that states. `Ok`: that decides or waits. `Err`: it holds, and this is the
/// subtype.
fn on_its_face(c: &mut C, j: Judgment, spine: &Spine, other: Val) -> Result<Tried, Val> {
    let (sub, before) = (c.type_of(spine.applied()), c.moves());
    let sub = c.force(sub);
    let View::Sub(base, face, partial) = c.view(sub) else {
        return Ok(waits(Blocked::TypeNotKnown));
    };
    let mut waiting = false;
    for s in c.clauses(face) {
        let [base, partial, other] = [base, partial, other].map(|v| c.subst(v, s));
        let stated = c.app(partial, Val::STAR);
        match c.premise(j.cx, base, other, stated) {
            Answer::Holds => {}
            Answer::Waits => waiting = true,
            Answer::Differs => return Ok(Tried::Said(Said::Is(false))),
        }
    }
    match waiting {
        _ if c.moves() != before => Ok(Tried::Said(Said::Again(j.met[0], j.met[1]))),
        true => Ok(waits(Blocked::StuckElimination)),
        false => Err(sub),
    }
}

/// By η at the subtype it is the blank against `in` of the other side.
pub fn out(c: &mut C, j: Judgment, spine: &Spine, other: Val, free: bool) -> Tried {
    let sub = match on_its_face(c, j, spine, other) {
        Ok(tried) => return tried,
        Err(_) if !free => return waits(Blocked::StuckElimination),
        Err(sub) => sub,
    };
    let inside = c.mk(Kind::InS, 0, [other]);
    match c.at_type(j, sub, |c, j| solve(c, j, spine, [inside; 2])) {
        Tried::Refused(Solvers::Occurs { .. }) if j.a.waits() || j.b.waits() => {
            Tried::Said(Said::GoesOn)
        }
        Tried::Refused(Solvers::Occurs { .. })
            if c.is_introduction(j.a) || c.is_introduction(j.b) =>
        {
            Tried::Said(Said::Eta)
        }
        tried => tried,
    }
}

/// Two bare `out`s of one blank: at one subtype, the blank's own pair.
pub fn both_out(c: &mut C, j: Judgment, [x, y]: [&Spine; 2]) -> Option<Said> {
    let subs = [on_its_face(c, j, x, j.b), on_its_face(c, j, y, j.a)];
    let [Err(sub), Err(other)] = subs else {
        return subs.into_iter().find_map(|it| match it {
            Ok(Tried::Said(said)) => Some(said),
            _ => None,
        });
    };
    c.stand(j.cx, Val::NONE, sub, other).ok()?;
    match c.premise(j.cx, sub, x.applied(), y.applied()) {
        Answer::Waits => None,
        answer => Some(Said::Is(answer == Answer::Holds)),
    }
}

/// The reading that opens calls; none if that costs too much for now.
fn opening(c: &mut C, j: Judgment, ren: &mut Ren, [v, ty]: [Val; 2]) -> Option<Result<Tm, Stop>> {
    (ren.opens, ren.opens_all, ren.stamp) = (true, true, c.stamp());
    *c.openings() = u32::MAX;
    c.within(if j.cx.late { u64::MAX } else { super::A_LOOK }, |m| {
        m.read_at(ren, v, ty, ren.src)
    })
}

/// A stand-in on the way to the offense does without what its term does not name.
fn sheds(c: &mut C, ren: &Ren, v: Val) -> bool {
    let stop = c.read(ren, v).expect_err("an offense");
    Vec::from_iter(c.path(stop))
        .into_iter()
        .any(|v| match c.view(v) {
            View::Blank(id, _) => c.host.role(id) == Role::StandIn && c.host.narrow(id),
            _ => false,
        })
}

/// The folded reading offends.
fn opened(
    c: &mut C,
    j: Judgment,
    spine: &Spine,
    inverse: &mut Inverse,
    other: Val,
    again: &mut bool,
) -> Result<Tm, Tried> {
    c.meter.probe();
    let (id, said) = (spine.id, |it| Err(Tried::Said(it)));
    if other.tag() == Tag::Lam || c.kind_of(other) == Some(Kind::ExtLam) {
        return said(Said::Eta);
    }
    let ren = &mut inverse.ren;
    // (what is read later may let the term through)
    if j.cx.late && sheds(c, ren, other) {
        return said(Said::Again(j.met[0], j.met[1]));
    }
    if let Some(tried) = one_element(c, j, spine) {
        return Err(tried);
    }
    let (subject, ty) = (told::blank(id), c.type_of(spine.applied()));
    let out_of_scope = |level| Solvers::OutOfScope { subject, level };
    if let Some(found) = at_an_end(c, j, inverse, other, again) {
        return found.map_err(|l| Tried::Refused(out_of_scope(l)));
    }
    let ren = &mut inverse.ren;
    (ren.opens, ren.opens_all, ren.way, ren.stamp) = (true, true, Way::Scan, c.stamp());
    ren.elements = c.host.stage() >= Stage::Last;
    *c.openings() = u32::MAX;
    let before = c.moves();
    let work = if j.cx.late { u64::MAX } else { super::A_LOOK };
    let found = within(c, |c| c, work, |c| scan::scan(c, j, inverse, other));
    inverse.ren.way = Way::Inner;
    let Some(found) = found else {
        return Err(waits(Blocked::Scope));
    };
    if found.occurs && other.waits() {
        let head = c.force(other);
        let binds = head.tag() == Tag::Lam || c.kind_of(head) == Some(Kind::ExtLam);
        if binds || c.blocker(head) == Some(id) {
            return said(Said::GoesOn);
        }
    }
    if found.projected && j.cx.late && record::split(c.host, spine) {
        return said(Said::Again(j.met[0], j.met[1]));
    }
    // (beside a hole the text is a sketch, and is told of this when the hole is filled)
    if let Some(Some(_)) = found.rigid {
        let mut open = Vec::new();
        c.every_open(other, &mut Default::default(), &mut open);
        if let Some(hole) = open
            .into_iter()
            .flatten()
            .find(|&b| c.host.role(b) == Role::Hole)
        {
            c.note(conv::On::Blank(hole));
            return Err(waits(Blocked::Hole));
        }
    }
    match found.rigid {
        Some(None) => return Err(Tried::Refused(Solvers::Occurs { subject })),
        Some(Some(l)) => return Err(Tried::Refused(out_of_scope(l))),
        None => {}
    }
    for (n, levels) in found.prune.iter().cloned() {
        match prune(c.host, n, levels) {
            true => c.host.note_narrowed(n, Some(id)),
            false => c.note(conv::On::Blank(n)),
        }
    }
    for &(n, level) in &found.prune_from {
        match prune_from(c.host, n, level) {
            true => c.host.note_narrowed(n, Some(id)),
            false => c.note(conv::On::Blank(n)),
        }
    }
    if c.moves() != before {
        return said(Said::Again(j.met[0], j.met[1]));
    }
    if found.stays {
        return Err(waits(found.why));
    }
    let stop = match opening(c, j, &mut inverse.ren, [other, ty]) {
        Some(Ok(t)) => return Ok(t),
        Some(Err(stop)) => stop,
        None => return Err(waits(Blocked::Scope)),
    };
    if gets_its_place(c, inverse, stop) {
        (inverse.ren.opens, inverse.ren.opens_all) = (false, false);
        loop {
            match c.read(&inverse.ren, other) {
                Ok(t) => return Ok(t),
                Err(stop) if gets_its_place(c, inverse, stop) => {}
                Err(_) => return opened(c, j, spine, inverse, other, again),
            }
        }
    }
    if let Some(&x) = found.doubtful.first()
        && inverse.repeated.is_empty()
        && !inverse.ren.has_nested()
        && hangs_on(c, j, other, &found.doubtful)
    {
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = c.view(x) else {
            unreachable!()
        };
        return Err(Tried::Refused(out_of_scope(l)));
    }
    Err(waits(found.why))
}

/// Does the value differ for good from its copy at new variables?
fn hangs_on(c: &mut C, mut j: Judgment, v: Val, variables: &[Val]) -> bool {
    let (mut terms, mut atoms) = (Vec::new(), Vec::new());
    for (&x, l) in variables.iter().zip(j.cx.depth..) {
        match c.view(x) {
            View::Dim(i) => atoms.push((i, Val::dim(l))),
            View::CofVar(i) => atoms.push((i, Val::cof_var(l))),
            _ => {
                let ty = c.type_of(x);
                terms.push((x, c.var(l as usize, ty)));
            }
        }
    }
    j.cx.depth += variables.len() as u32;
    let s = c.substitution(&mut atoms, Default::default());
    let copy = c.replaced(v, &terms);
    let (copy, ty) = (c.subst(copy, s), c.type_of_pair(j).unwrap_or(Val::NONE));
    let work = if j.cx.late { u64::MAX } else { super::A_LOOK };
    c.within(work, |m| Conv::new(m).stand(j.cx, ty, v, copy)) == Some(Err(Vec::new()))
}

/// The dimensions that offend in the folded value, if nothing else does.
fn unseen(c: &mut C, inverse: &Inverse, v: Val) -> Vec<u32> {
    let mut ren = inverse.ren.clone();
    (ren.way, ren.notes, ren.stamp) = (Way::Scan, true, c.stamp());
    c.dimensions_met();
    let alone = c.read_back(&ren, v, ren.src).is_ok();
    let mut dims = c.dimensions_met();
    dims.retain(|_| alone);
    dims.sort_unstable();
    dims.dedup();
    dims
}

/// A solution cannot name the dimensions that the blank does not see, so it is the value at their ends. Err: one dimension, on which the
/// value depends.
fn at_an_end(
    c: &mut C,
    j: Judgment,
    inverse: &Inverse,
    other: Val,
    again: &mut bool,
) -> Option<Result<Tm, u32>> {
    let (dims, mut ren) = (unseen(c, inverse, other), inverse.ren.clone());
    let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
    for end in [Val::ZERO, Val::ONE]
        .into_iter()
        .filter(|_| !dims.is_empty())
    {
        let mut map = Vec::from_iter(dims.iter().map(|&i| (i, end)));
        let s = c.substitution(&mut map, Default::default());
        let end = c.subst(other, s);
        (ren.way, ren.stamp) = (Way::Normal, c.stamp());
        if let Ok(t) = c.read(&ren, end)
            && c.first_in_term(t).is_none()
        {
            match (c.stand(j.cx, ty, end, other), &dims[..]) {
                (Err(met), &[i]) if met.is_empty() => return Some(Err(i)),
                (Err(met), _) if met.is_empty() => return None,
                (stands, _) => *again = stands.is_err(),
            }
            return Some(Ok(t));
        }
    }
    None
}

/// The open blanks to which the faces of its type may compute it.
fn named_on_its_faces(m: &mut Machine, g: BlankId) -> Vec<BlankId> {
    let (mut depth, mut ty, mut open) = (m.row(g).cx.depth, m.row(g).ty, Vec::new());
    while ty.meta() {
        ty = m.force(ty);
        let (sides, next) = match m.view(ty) {
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let (class, x) = m.variable(depth, dom);
                let end = (class != Entry::Proof).then(|| m.pi_cod(ty, x));
                (Vec::new(), end.unwrap_or(Val::NONE))
            }
            View::Ext(n, ..) => {
                let dims = m.new_dims(depth, ty);
                depth += n;
                (m.boundary(ty, dims).to_vec(), m.family(ty, dims))
            }
            View::Sub(base, _, partial) => (vec![partial], base),
            _ => break,
        };
        (sides.into_iter()).for_each(|it| m.every_open(it, &mut Default::default(), &mut open));
        (depth, ty) = (depth + 1, next);
    }
    open.into_iter().flatten().collect()
}

/// Does the blank stand in the term behind the guard, or does the guard wait for it?
/// A term that is not built yet may name what the lets of its context name.
fn in_the_way(el: &mut El, g: BlankId, id: BlankId, seen: &mut (Set<BlankId>, Set<u64>)) -> bool {
    if g == id || !seen.0.insert(g) || el.role(g) == Role::Free {
        return g == id;
    }
    el.m.deeper();
    let Some(waited) = el.waits_for(g) else {
        return true;
    };
    let mut named = Vec::from_iter(waited.into_iter().filter_map(|on| match on {
        On::Blank(b) => Some(b).filter(|&b| el.is_open(b)),
        On::Level(_) => None,
    }));
    let form = el.lifts.forms_that_wait.iter().find(|it| it.0 == g);
    for t in form.map(|it| it.1).into_iter().flatten() {
        el.m.open_blanks_of(t, &mut named);
    }
    if let Some(term) = el.behind(g) {
        let term = el.m.without_lets(el.origin(g).cx.k, term);
        el.m.open_blanks_of(term, &mut named);
    } else if el.role(g) == Role::StandIn {
        let (cx, mut open) = (el.m.row(g).cx, Vec::new());
        let mut lets = cx.all_lets();
        while lets != Val::NONE && seen.1.insert(lets.0) {
            let level = el.m.count(lets) - 1;
            el.m.every_open(el.m.at_level(cx.env, level), &mut seen.1, &mut open);
            lets = el.m.outer(cx, level).all_lets();
        }
        named.extend(open.into_iter().flatten());
    }
    named.into_iter().any(|b| in_the_way(el, b, id, seen))
}
