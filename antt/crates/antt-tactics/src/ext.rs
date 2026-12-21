// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ext`: cubical extensionality tactic for `Path` and `PathP` goals.
//!
//! Shapes: `ext by L t`, `ext by L`, `ext t`, `ext`.
//! Recursively reduces `Path` / `PathP` goals across:
//! 1. Propositions (automatically closed via `hlevel` + `prop→path_p`),
//! 2. User-listed extensionality lemmas in `L` (e.g. `ua`, `HProp.ext`, `sip`),
//! 3. Cubical function extensionality (both constant-domain `Π` and dependent-domain `PathP` via `fun_ext_dep`),
//! 4. Records and flat `Σ`-types (automatically dropping propositional fields and collapsing
//!    0 remaining fields to closed, 1 field directly to its reduced type, and `m >= 2` fields
//!    to a flat dependent tuple).
//!
//! When a trailing term `t` is given, `t` is checked against the reduced goal via `tc.rest`.
//! With no trailing term, remaining paths are closed by reflexivity (`try_refl`).

use crate::added::*;
use crate::fields;
use crate::hlevel;
use crate::hlevel::higher::hlevel_ty;
use crate::no::{Class, Part};
use crate::rules::{Fact, Given as GivenTerm, Listed, Lists, Rules, quoted};
use crate::search::fit::Rule;
use crate::search::proof::Proof;
use crate::search::seeker::Seeker;
use crate::search::{List, determined};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Binder, Cx, Name, Node, RecId, Tm, Val, View};
use std::rc::Rc;

/// Prelude lemmas that `ext` names directly.
pub(crate) const LEMMAS: [&str; 2] = ["prop→path_p", "fun_ext_dep"];

/// Step budget per `hlevel` proposition check inside `ext`.
const HLEVEL_BUDGET: u64 = 200_000;
/// Maximum recursion depth for extensionality reductions.
const MAX_DEPTH: usize = 32;

struct State {
    hlevel_rules: hlevel::Rules,
    ext_facts: Rc<[Fact]>,
    givens: Vec<GivenTerm>,
    listed: Rc<[Listed]>,
    /// `(fact_idx, goal)` currently active on the call stack, to prevent custom-lemma loops.
    active: Vec<(usize, Val)>,
    /// List entry indices used by custom extensionality lemmas or `hlevel`.
    used_entries: Vec<usize>,
    /// Whether `hlevel` discharged a proposition or an h-level premise.
    used_hlevel: bool,
    /// Names of declared record fields dropped automatically via extensionality / `hlevel`.
    dropped_fields: Vec<Name>,
    /// First declared record that could not be unpacked because one of its fields is private.
    shut: Option<RecId>,
}

impl State {
    fn mark_used(&mut self, entry: usize) {
        if entry < self.listed.len() && !self.used_entries.contains(&entry) {
            self.used_entries.push(entry);
        }
    }

    fn note_dropped(&mut self, name: Name) {
        if !self.dropped_fields.contains(&name) {
            self.dropped_fields.push(name);
        }
    }

    fn prove_hlevel(&mut self, tc: &mut Tc, cx: Cx, goal: Val) -> Option<Tm> {
        let mut h_used = Vec::new();
        let pf = tc
            .a_look(HLEVEL_BUDGET, |tc| {
                hlevel::prove_in(
                    tc,
                    cx,
                    self.givens.clone(),
                    &self.hlevel_rules,
                    goal,
                    &mut h_used,
                )
            })
            .flatten()?;
        self.used_hlevel = true;
        for entry in h_used {
            self.mark_used(entry);
        }
        Some(pf)
    }
}

enum Reduced {
    /// Completely proved in `cx` with no remaining subgoal.
    Closed(Tm),
    /// Reduced to `ty` (in `cx`), with `body` valid in `cx, r : ty` (`var(0)` is `r`)
    /// proving the original goal.
    Need { ty: Tm, body: Tm, changed: bool },
}

impl Reduced {
    fn unchanged(tc: &mut Tc, cx: Cx, goal: Val) -> Self {
        Reduced::Need {
            ty: tc.m.quote(cx, goal),
            body: tc.index(0),
            changed: false,
        }
    }
}

fn lam_dim(tc: &mut Tc, name: &str, body: Tm) -> Tm {
    let i = tc.m.name(name);
    tc.m.out().lam(i, Binder::Dim, body)
}

/// Substitutes `arg` (valid in `cx + d`) for `var(0)` in `body` (valid in `cx, r : ty`),
/// shifting `cx`'s variables from `x >= 1` to `x - 1 + d`.
fn subst0(tc: &mut Tc, body: Tm, arg: Tm, d: u32) -> Tm {
    tc.m.substitute(body, &|m, x| {
        if x == 0 { arg } else { m.out().var(x - 1 + d) }
    })
}

/// Dependent subgoal accumulator: tracks `cx, u_0 : open[0], ..., u_{m-1} : open[m-1]`.
struct Subgoals {
    cx: Cx,
    open: Vec<Tm>,
}

impl Subgoals {
    fn new(cx: Cx) -> Self {
        Self {
            cx,
            open: Vec::new(),
        }
    }

    /// Records a reduced subgoal, extending `self.cx` if open, and returns `(proof_tm, count)`
    /// where `proof_tm` lives in `self.cx` (= initial `cx + count`).
    fn push(&mut self, tc: &mut Tc, reduced: Reduced) -> (Tm, usize) {
        let tm = match reduced {
            Reduced::Closed(pf) => pf,
            Reduced::Need { ty, body, .. } => {
                self.open.push(ty);
                let ty_val = tc.m.eval_in(self.cx.env, ty);
                (self.cx, _) = tc.m.assume(self.cx, ty_val);
                body
            }
        };
        (tm, self.open.len())
    }

    /// Shifts a previously recorded `(tm, at)` into `self.cx` plus `extra` inner binders.
    fn lift(&self, tc: &mut Tc, (tm, at): (Tm, usize), extra: u32) -> Tm {
        tc.m.shift(tm, (self.open.len() - at) as u32 + extra)
    }

    /// Assembles `term` (valid in `self.cx`) into a [`Reduced`] in the initial `cx`.
    fn finish(self, tc: &mut Tc, term: Tm) -> Reduced {
        let m = self.open.len();
        match m {
            0 => Reduced::Closed(term),
            1 => Reduced::Need {
                ty: self.open[0],
                body: term,
                changed: true,
            },
            _ => {
                let names: Vec<_> = (0..m).map(|k| tc.m.name(&k.to_string())).collect();
                let labels = tc.m.out().labels(&names);
                let tuple_ty = tc.mk(Node::RecTy(labels, &self.open));
                let mu = m as u32;
                let body = tc.m.substitute(term, &|machine, idx| {
                    if idx < mu {
                        let slot = (mu - 1 - idx) as usize;
                        let r = machine.out().var(0);
                        machine.out().mk(Node::Proj(r, names[slot]))
                    } else {
                        machine.out().var(idx - mu + 1)
                    }
                });
                Reduced::Need {
                    ty: tuple_ty,
                    body,
                    changed: true,
                }
            }
        }
    }
}

/// Whether `ty` ends in a `Path` / `PathP` under zero or more leading term `Π` binders.
fn ends_in_path(tc: &mut Tc, mut cx: Cx, mut ty: Val) -> bool {
    while let Some((dom, pi)) = tc.term_pi(ty) {
        let x;
        (cx, x) = tc.m.assume(cx, dom);
        ty = tc.m.pi_cod(pi, x);
    }
    tc.ends(ty).is_some()
}

/// Tries to apply one of the user-listed custom extensionality lemmas in `state.ext_facts`.
fn try_custom_lemmas(
    state: &mut State,
    tc: &mut Tc,
    cx: Cx,
    goal: Val,
    depth: usize,
) -> Res<Option<Reduced>> {
    // 0-argument listed terms (e.g. a local proof `p : a ≡ b` listed in `ext by p`)
    for k in 0..state.givens.len() {
        let (ty, val, entry) = (
            state.givens[k].ty,
            state.givens[k].val,
            state.givens[k].entry,
        );
        if tc.m.conv_ty(cx.depth as usize, ty, goal) {
            if let Some(entry) = entry {
                state.mark_used(entry);
            }
            return Ok(Some(Reduced::Closed(tc.m.quote_at(cx, val, goal))));
        }
    }
    if state.ext_facts.is_empty() || depth >= MAX_DEPTH {
        return Ok(None);
    }
    let has = Lists {
        equations: Rc::default(),
        givens: state.givens.clone(),
        facts: state.ext_facts.clone(),
    };
    let mut rules = Rules::of(has, Rc::default(), state.listed.clone());
    (rules.left, rules.rounds.second) = ((u32::MAX, u32::MAX), true);
    let s = &mut rules.search;
    (
        s.searches,
        s.peels,
        s.by_normal_forms,
        s.keeps_the_listed,
        s.looks_up,
    ) = (true, false, true, true, true);
    s.allow_unknowns();

    let count = state.ext_facts.len();
    for n in 0..count {
        if state
            .active
            .iter()
            .any(|&(idx, g)| idx == n && tc.m.conv_ty(cx.depth as usize, g, goal))
        {
            continue;
        }
        let mut seeker = if tc.bars_the_hypotheses() {
            Seeker::without_hypotheses(tc, &mut rules, cx)
        } else {
            Seeker::new(tc, &mut rules, cx)
        };
        let Some(mut fitted) = seeker.fits(&Rule::Fact(n), goal) else {
            continue;
        };
        let saved = (
            state.used_entries.len(),
            state.dropped_fields.len(),
            state.used_hlevel,
        );
        state.active.push((n, goal));
        let mut subgoals = Subgoals::new(cx);
        let mut ok = true;
        while let Some(premise) = seeker.premise(&mut fitted) {
            let forced_premise = seeker.tc.m.force(premise);
            if matches!(seeker.tc.m.view(forced_premise), View::Type(_)) {
                ok = false;
                break;
            }
            if hlevel::says_a_level(seeker.tc, subgoals.cx, premise)
                && let Some(pf) = state.prove_hlevel(seeker.tc, subgoals.cx, premise)
            {
                let val = seeker.tc.m.eval_in(subgoals.cx.env, pf);
                if !seeker.fill_and_lay(&mut fitted, Proof::plain(val)) {
                    ok = false;
                    break;
                }
                continue;
            }
            let reduced = reduce(state, seeker.tc, subgoals.cx, premise, depth + 1)?;
            let (tm, _) = subgoals.push(seeker.tc, reduced);
            seeker.advance(&mut fitted, subgoals.cx);
            let val = seeker.tc.m.eval_in(subgoals.cx.env, tm);
            if !seeker.fill_and_lay(&mut fitted, Proof::plain(val)) {
                ok = false;
                break;
            }
        }
        let made = if ok { seeker.made(fitted) } else { None };
        state.active.pop();
        if let Some(proof) = made {
            for k in rules.search.used_by(proof.by) {
                if let Some(entry) = state.givens.get(k).and_then(|g| g.entry) {
                    state.mark_used(entry);
                }
            }
            state.mark_used(state.ext_facts[n].of.entry);
            let term = tc.m.quote_at(subgoals.cx, proof.val, goal);
            return Ok(Some(subgoals.finish(tc, term)));
        }
        state.used_entries.truncate(saved.0);
        state.dropped_fields.truncate(saved.1);
        state.used_hlevel = saved.2;
    }
    Ok(None)
}

/// Core recursive extensionality reduction of `goal` in `cx`.
fn reduce(state: &mut State, tc: &mut Tc, cx: Cx, goal: Val, depth: usize) -> Res<Reduced> {
    tc.m.deeper();
    if depth >= MAX_DEPTH {
        return Ok(Reduced::unchanged(tc, cx, goal));
    }

    // 0. Leading term Π binders: reduce under the binder and re-abstract.
    if let Some((dom, pi)) = tc.term_pi(goal) {
        let name = tc.m.terms.binder(tc.m.text_in(pi));
        let dom_tm = tc.m.quote(cx, dom);
        let (cx_x, x) = tc.m.assume(cx, dom);
        let cod = tc.m.pi_cod(pi, x);
        return Ok(match reduce(state, tc, cx_x, cod, depth)? {
            Reduced::Closed(pf) => Reduced::Closed(tc.m.out().lam(name, Binder::Term, pf)),
            Reduced::Need {
                ty: inner_ty,
                body: inner_body,
                changed,
            } => {
                if !changed {
                    Reduced::unchanged(tc, cx, goal)
                } else {
                    let new_ty = tc.m.out().pi(name, dom_tm, inner_ty);
                    // inner_body is in `cx, x(1), r_inner(0)`; target under `λ x` is `cx, r_outer(1), x(0)`.
                    let subbed = tc.m.substitute(inner_body, &|m, idx| match idx {
                        0 => {
                            let r_outer = m.out().var(1);
                            let x_var = m.out().var(0);
                            m.out().app(r_outer, &[x_var])
                        }
                        1 => m.out().var(0),
                        k => m.out().var(k),
                    });
                    let new_body = tc.m.out().lam(name, Binder::Term, subbed);
                    Reduced::Need {
                        ty: new_ty,
                        body: new_body,
                        changed: true,
                    }
                }
            }
        });
    }

    // Check if `goal` is a Path / PathP.
    let Some((lhs, rhs, at_0)) = tc.ends(goal) else {
        // Non-path goal: still allow custom extensionality lemmas (e.g. `isoToEquiv` chained after `ua`).
        if let Some(res) = try_custom_lemmas(state, tc, cx, goal, depth)? {
            return Ok(res);
        }
        return Ok(Reduced::unchanged(tc, cx, goal));
    };

    let forced_goal = tc.m.force(goal);
    let (cx_i, i_val) = tc.m.assume(cx, Val::INTERVAL);
    let run_i = tc.m.run_of(&[i_val]);
    let fam_i_raw = tc.m.family(forced_goal, run_i);
    let fam_i = tc.m.force(fam_i_raw);
    let run_1 = tc.m.run_of(&[Val::ONE]);
    let at_1_raw = tc.m.family(forced_goal, run_1);
    let at_1 = tc.m.force(at_1_raw);
    let at_0 = tc.m.force(at_0);
    let is_const = tc.m.conv_ty(cx_i.depth as usize, fam_i, at_0);

    // 1. Proposition short-circuit via `hlevel` on `IsProp (T 1)`.
    {
        let at_1_tm = tc.m.quote(cx, at_1);
        let p2pp = if is_const {
            None
        } else {
            tc.kan(cx, at_1_tm)
                .and_then(|l| tc.derive_def("prop→path_p", &[l]))
        };
        if is_const || p2pp.is_some() {
            let is_prop_tm = hlevel_ty(tc, at_1_tm, 1);
            let is_prop_val = tc.m.eval_in(cx.env, is_prop_tm);
            if let Some(pf_prop) = state.prove_hlevel(tc, cx, is_prop_val) {
                let lhs_tm = tc.m.quote_at(cx, lhs, at_0);
                let rhs_tm = tc.m.quote_at(cx, rhs, at_1);
                if let Some(p2pp) = p2pp {
                    let fam_tm = tc.m.quote(cx_i, fam_i);
                    let line = lam_dim(tc, "i", fam_tm);
                    return Ok(Reduced::Closed(
                        tc.app(p2pp, &[line, pf_prop, lhs_tm, rhs_tm]),
                    ));
                }
                return Ok(Reduced::Closed(tc.app(pf_prop, &[lhs_tm, rhs_tm])));
            }
        }
    }

    // 2. Custom extensionality lemmas from `by L`.
    if let Some(res) = try_custom_lemmas(state, tc, cx, goal, depth)? {
        return Ok(res);
    }

    // 3. Cubical Π extensionality.
    if let Some((dom_i, pi_i)) = tc.term_pi(fam_i)
        && let Some((dom_0, pi_0)) = tc.term_pi(at_0)
        && let Some((_dom_1, pi_1)) = tc.term_pi(at_1)
    {
        if tc.m.conv_ty(cx_i.depth as usize, dom_i, dom_0) {
            // Constant domain `(x : A) → B i x`: push `⟨i⟩` under `λ x`.
            let x_name = tc.m.terms.binder(tc.m.text_in(pi_i));
            let dom_tm = tc.m.quote(cx, dom_0);
            let (cx_x, x) = tc.m.assume(cx, dom_0);
            let (cx_xi, i_inner) = tc.m.assume(cx_x, Val::INTERVAL);
            let run_inner = tc.m.run_of(&[i_inner]);
            let pi_at_i_raw = tc.m.family(forced_goal, run_inner);
            let pi_at_i = tc.m.force(pi_at_i_raw);
            let cod_at_i = tc.m.pi_cod(pi_at_i, x);
            let fam_inner_tm = tc.m.quote(cx_xi, cod_at_i);
            let lhs_x = tc.m.app(lhs, x);
            let rhs_x = tc.m.app(rhs, x);
            let at_0_x = tc.m.pi_cod(pi_0, x);
            let at_1_x = tc.m.pi_cod(pi_1, x);
            let lhs_x_tm = tc.m.quote_at(cx_x, lhs_x, at_0_x);
            let rhs_x_tm = tc.m.quote_at(cx_x, rhs_x, at_1_x);
            let inner_goal_tm = tc.path_type(fam_inner_tm, lhs_x_tm, rhs_x_tm);
            let inner_goal_val = tc.m.eval_in(cx_x.env, inner_goal_tm);

            return Ok(match reduce(state, tc, cx_x, inner_goal_val, depth + 1)? {
                Reduced::Closed(pf) => {
                    // pf is in `cx, x(0)`; target under `⟨i⟩ λ x.` is `cx, i(1), x(0)`.
                    let pf_shifted = tc.m.shifted(pf, 1, 1);
                    let i_var = tc.index(1);
                    let at_i = tc.mk(Node::ExtApp(pf_shifted, &[i_var]));
                    let lam = tc.m.out().lam(x_name, Binder::Term, at_i);
                    Reduced::Closed(tc.path(lam))
                }
                Reduced::Need {
                    ty: inner_ty,
                    body: inner_body,
                    ..
                } => {
                    let new_ty = tc.m.out().pi(x_name, dom_tm, inner_ty);
                    // inner_body is in `cx, x(1), r_inner(0)`; target under `⟨i⟩ λ x.` is `cx, r(2), i(1), x(0)`.
                    let subbed = tc.m.substitute(inner_body, &|m, idx| match idx {
                        0 => {
                            let r = m.out().var(2);
                            let x_var = m.out().var(0);
                            m.out().app(r, &[x_var])
                        }
                        1 => m.out().var(0),
                        k => m.out().var(k + 1),
                    });
                    let i_var = tc.index(1);
                    let at_i = tc.mk(Node::ExtApp(subbed, &[i_var]));
                    let lam = tc.m.out().lam(x_name, Binder::Term, at_i);
                    Reduced::Need {
                        ty: new_ty,
                        body: tc.path(lam),
                        changed: true,
                    }
                }
            });
        } else {
            // Dependent domain `(x : A i) → B i x`: reduce via `Prim.Derive.fun_ext_dep`.
            let a_fam_tm = tc.m.quote(cx_i, dom_i);
            let a_line = lam_dim(tc, "i", a_fam_tm);
            let (cx_ix, x_i) = tc.m.assume(cx_i, dom_i);
            let b_ix = tc.m.pi_cod(pi_i, x_i);
            let b_ix_tm = tc.m.quote(cx_ix, b_ix);
            let x_name = tc.m.terms.binder(tc.m.text_in(pi_i));
            let b_lam_x = tc.m.out().lam(x_name, Binder::Term, b_ix_tm);
            let b_fam = lam_dim(tc, "i", b_lam_x);

            let dom_0_tm = tc.m.quote(cx, dom_0);
            if let Some(l_a) = tc.kan(cx, dom_0_tm)
                && let Some(l_b) = tc.kan(cx_ix, b_ix_tm)
                && let Some(fed) = tc.derive_def("fun_ext_dep", &[l_a, l_b])
            {
                let lhs_tm = tc.m.quote_at(cx, lhs, at_0);
                let rhs_tm = tc.m.quote_at(cx, rhs, at_1);
                let fed_applied = tc.app(fed, &[a_line, b_fam, lhs_tm, rhs_tm]);
                // The last argument of `fun_ext_dep` is the pointwise proof, with its path binder in scope.
                if let Ok(ty) = tc.infer(cx, fed_applied)
                    && let Some((premise, _)) = tc.term_pi(ty)
                {
                    return Ok(match reduce(state, tc, cx, premise, depth + 1)? {
                        Reduced::Closed(pf) => Reduced::Closed(tc.app(fed_applied, &[pf])),
                        Reduced::Need {
                            ty: inner_ty,
                            body: inner_body,
                            ..
                        } => {
                            let fed1 = tc.m.shift(fed_applied, 1);
                            Reduced::Need {
                                ty: inner_ty,
                                body: tc.app(fed1, &[inner_body]),
                                changed: true,
                            }
                        }
                    });
                }
            }
        }
    }

    // 4. Records and flat Σ-types: walk fields, drop props via `hlevel`, reduce data fields.
    if let Some((_at_i, fields_i, labels_i)) = tc.m.record_fields(fam_i) {
        let declared = fields::declared_record(tc.m, fam_i);
        let visible = match declared {
            Some(r) if fields::private_field(tc, r).is_some() => {
                state.shut.get_or_insert(r);
                false
            }
            _ => true,
        };
        if visible {
            let n = fields_i.len();
            if n == 0 {
                let empty = tc.mk(Node::Rec(labels_i, &[]));
                return Ok(Reduced::Closed(tc.path(empty)));
            }
            let names: Vec<_> = tc.m.terms.labels(labels_i).to_vec();
            let Some((at_0_rec, fields_0, _)) = tc.m.record_fields(at_0) else {
                return Ok(Reduced::unchanged(tc, cx, goal));
            };
            let Some((at_1_rec, fields_1, _)) = tc.m.record_fields(at_1) else {
                return Ok(Reduced::unchanged(tc, cx, goal));
            };
            let fields_0: Vec<Tm> = fields_0.to_vec();
            let fields_1: Vec<Tm> = fields_1.to_vec();

            let mut subgoals = Subgoals::new(cx);
            let mut field_paths: Vec<(Tm, usize)> = Vec::new();
            let mut lhs_fields: Vec<Val> = Vec::with_capacity(n);
            let mut rhs_fields: Vec<Val> = Vec::with_capacity(n);

            for k in 0..n {
                let (sub_cx_i, i_k) = tc.m.assume(subgoals.cx, Val::INTERVAL);
                let run_k = tc.m.run_of(&[i_k]);
                let fam_k_rec_raw = tc.m.family(forced_goal, run_k);
                let fam_k_rec = tc.m.force(fam_k_rec_raw);
                let Some((at_k_rec, fields_k, _)) = tc.m.record_fields(fam_k_rec) else {
                    return Ok(Reduced::unchanged(tc, cx, goal));
                };
                let field_k_tm_raw = fields_k[k];
                let mut earlier_i = Vec::with_capacity(k);
                for &path in &field_paths {
                    let p_s = subgoals.lift(tc, path, 1);
                    let i_var = tc.index(0);
                    let p_at_i_tm = tc.mk(Node::ExtApp(p_s, &[i_var]));
                    earlier_i.push(tc.m.eval_in(sub_cx_i.env, p_at_i_tm));
                }
                let field_k_ty_i = tc.m.eval_with(at_k_rec, &earlier_i, field_k_tm_raw);
                let field_k_fam_tm = tc.m.quote(sub_cx_i, field_k_ty_i);

                let ty_0_k = tc.m.eval_with(at_0_rec, &lhs_fields, fields_0[k]);
                let ty_1_k = tc.m.eval_with(at_1_rec, &rhs_fields, fields_1[k]);
                let lhs_k = tc.m.proj(lhs, names[k]);
                let rhs_k = tc.m.proj(rhs, names[k]);
                let lhs_k_tm = tc.m.quote_at(subgoals.cx, lhs_k, ty_0_k);
                let rhs_k_tm = tc.m.quote_at(subgoals.cx, rhs_k, ty_1_k);
                lhs_fields.push(lhs_k);
                rhs_fields.push(rhs_k);

                let field_goal_tm = tc.path_type(field_k_fam_tm, lhs_k_tm, rhs_k_tm);
                let field_goal_val = tc.m.eval_in(subgoals.cx.env, field_goal_tm);

                let reduced = reduce(state, tc, subgoals.cx, field_goal_val, depth + 1)?;
                if matches!(reduced, Reduced::Closed(_)) && declared.is_some() {
                    state.note_dropped(names[k]);
                }
                field_paths.push(subgoals.push(tc, reduced));
            }

            let i_var = tc.index(0);
            let mut rec_fields = Vec::with_capacity(n);
            for &path in &field_paths {
                let p_s = subgoals.lift(tc, path, 1);
                rec_fields.push(tc.mk(Node::ExtApp(p_s, &[i_var])));
            }
            let rec_at_i = tc.mk(Node::Rec(labels_i, &rec_fields));
            let rec_path = tc.path(rec_at_i);
            return Ok(subgoals.finish(tc, rec_path));
        }
    }

    // 5. Opaque / data / base type: leave the path as-is.
    Ok(Reduced::unchanged(tc, cx, goal))
}

/// Tries to close `ty` (in `cx`) automatically by introducing `Π` binders, tuples/records,
/// `only_element`s, and constant paths (`refl`) at every path leaf.
fn try_refl(tc: &mut Tc, cx: Cx, ty: Val) -> Option<Tm> {
    tc.m.deeper();
    let forced = tc.m.force(ty);
    if let Some((dom, pi)) = tc.term_pi(forced) {
        let name = tc.m.terms.binder(tc.m.text_in(pi));
        let (cx_x, x) = tc.m.assume(cx, dom);
        let cod = tc.m.pi_cod(pi, x);
        let inner = try_refl(tc, cx_x, cod)?;
        return Some(tc.m.out().lam(name, Binder::Term, inner));
    }
    if let Some((at, fields, labels)) = tc.m.record_fields(forced) {
        let visible = fields::declared_record(tc.m, forced)
            .is_none_or(|r| fields::private_field(tc, r).is_none());
        if !visible {
            return None;
        }
        let fields: Vec<Tm> = fields.to_vec();
        let mut vals = Vec::with_capacity(fields.len());
        let mut tms = Vec::with_capacity(fields.len());
        for f in fields {
            let f_ty = tc.m.eval_with(at, &vals, f);
            let tm = try_refl(tc, cx, f_ty)?;
            vals.push(tc.m.eval_in(cx.env, tm));
            tms.push(tm);
        }
        return Some(tc.mk(Node::Rec(labels, &tms)));
    }
    if let Some((lhs, rhs, at_0)) = tc.a_plain_path(cx, forced) {
        if tc.m.conv(cx.depth as usize, at_0, lhs, rhs) {
            let lhs_tm = tc.m.quote_at(cx, lhs, at_0);
            let shifted = tc.m.shift(lhs_tm, 1);
            return Some(tc.path(shifted));
        }
        return None;
    }
    fields::only_element(tc, cx.depth, forced)
}

fn finish_notes(tc: &mut Tc, cx: Cx, state: &State, left: Option<Val>, by_refl: bool) {
    // Emit `idle-entry` notes for unused direct entries or completely unused rulesets in `by L`.
    let mut idle_parts: Vec<Part> = Vec::new();
    let mut seen_sets: Vec<antt_tree::syntax::TmId> = Vec::new();
    for (k, item) in state.listed.iter().enumerate() {
        match item.by {
            None => {
                if !state.used_entries.contains(&k) {
                    idle_parts.push(item.written());
                }
            }
            Some(set) => {
                if !seen_sets.contains(&set) {
                    seen_sets.push(set);
                    let any_used = state
                        .listed
                        .iter()
                        .enumerate()
                        .any(|(j, it)| it.by == Some(set) && state.used_entries.contains(&j));
                    if !any_used {
                        idle_parts.push(quoted(set));
                    }
                }
            }
        }
    }
    if !idle_parts.is_empty() {
        tc.note(
            tc.at,
            "idle-entry",
            vec![("entries", Part::List(idle_parts))],
        );
    }
    // Editor hover / `antt info` summary.
    let dropped: Vec<Name> = state.dropped_fields.iter().copied().take(8).collect();
    let more_dropped = state.dropped_fields.len().saturating_sub(dropped.len());
    let mut used_in_order: Vec<usize> = state.used_entries.clone();
    used_in_order.sort_unstable();
    used_in_order.dedup();
    let used_parts: Vec<Part> = used_in_order
        .into_iter()
        .map(|k| state.listed[k].written())
        .collect();
    let used_hlevel = state.used_hlevel;
    tc.hover("ext", move |_tc| {
        vec![
            ("left", left.map_or(Part::Absent, |v| Part::Val(cx, v))),
            ("by_refl", Part::Flag(by_refl)),
            ("by_hlevel", Part::Flag(used_hlevel)),
            (
                "dropped",
                Part::List(dropped.into_iter().map(Part::Name).collect()),
            ),
            ("more_dropped", Part::Number(more_dropped as i128)),
            ("used", Part::List(used_parts)),
        ]
    });
}

pub fn ext(tc: &mut Tc, given: Given) -> Res<Made> {
    tc.doing = Part::Form("ext-reducing", Vec::new());
    let list = List::read(tc, &given, true)?;
    determined(tc, "ext-goal-is-not-determined")?;
    let rest = given.rests.first().copied();
    let cx = tc.cx;
    let goal = tc.goal;

    let hlevel_rules = hlevel::rules_from_facts(tc, list.facts.to_vec());
    let ext_facts: Rc<[Fact]> = list
        .facts
        .iter()
        .filter(|f| !hlevel::says_a_level(tc, cx, f.of.whole))
        .cloned()
        .collect();

    if !ends_in_path(tc, cx, goal) && ext_facts.is_empty() {
        let mut no = No::new(
            Kind::TacticRefused,
            Class::CallIllFormed,
            "ext-goal-is-no-path",
            tc.at,
        )
        .with("goal", Part::Val(cx, goal))
        .with("@vain", Part::Val(cx, goal));
        no.says_little = Some(4);
        return Err(no);
    }

    let mut state = State {
        hlevel_rules,
        ext_facts,
        givens: list.givens,
        listed: list.listed,
        active: Vec::new(),
        used_entries: Vec::new(),
        used_hlevel: false,
        dropped_fields: Vec::new(),
        shut: None,
    };

    match reduce(&mut state, tc, cx, goal, 0)? {
        Reduced::Closed(pf) => match rest {
            None => {
                finish_notes(tc, cx, &state, None, false);
                Ok(Made::of(pf))
            }
            Some(_) => Err(No::new(
                Kind::TacticRefused,
                Class::CallIllFormed,
                "ext-already-closed",
                tc.at,
            )),
        },
        Reduced::Need { ty, body, changed } => {
            if !changed {
                let shut = state
                    .shut
                    .and_then(|r| fields::shut(tc, r))
                    .unwrap_or(Part::Absent);
                return Err(No::new(
                    Kind::TacticRefused,
                    Class::NothingFound,
                    "ext-nothing-to-reduce",
                    tc.at,
                )
                .with("goal", Part::Val(cx, goal))
                .with("shut", shut)
                .with("@vain", Part::Val(cx, goal)));
            }
            match rest {
                Some(text) => {
                    let ty_val = tc.m.eval_in(cx.env, ty);
                    finish_notes(tc, cx, &state, Some(ty_val), false);
                    let _ = tc.rest(text, Some(ty_val));
                    Ok(Made::of(body))
                }
                None => {
                    let ty_val = tc.m.eval_in(cx.env, ty);
                    if let Some(pf) = try_refl(tc, cx, ty_val) {
                        finish_notes(tc, cx, &state, Some(ty_val), true);
                        return Ok(Made::of(subst0(tc, body, pf, 0)));
                    }
                    let shut = state
                        .shut
                        .and_then(|r| fields::shut(tc, r))
                        .unwrap_or(Part::Absent);
                    Err(No::new(
                        Kind::NoProofFound,
                        Class::NothingFound,
                        "ext-does-not-close",
                        tc.at,
                    )
                    .with("left", Part::Val(cx, ty_val))
                    .with("shut", shut)
                    .with("@vain", Part::Val(cx, ty_val)))
                }
            }
        }
    }
}
