// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Thin wrappers calling `Prim.Derive`'s parametric `HLevel (n : HNat)` closure lemmas
//! (`hlevel_suc`, `retract_hlevel`, `PathP_retract`, `Id_retract`,
//! `Π_hlevel`, `Σ_hlevel`, `Or_hlevel`, `prop→path_p`).

use super::leads::LevelKind;
use crate::added::*;
use crate::search::fit::Shaped;
use crate::tc::Tc;
use antt_values::{Binder, ConId, Cx, DataId, Node, Tm, Val, View};

fn pi(tc: &mut Tc, name: &str, dom: Tm, cod: Tm) -> Tm {
    let x = tc.m.name(name);
    tc.m.out().pi(x, dom, cod)
}

fn lam_term(tc: &mut Tc, name: &str, body: Tm) -> Tm {
    let x = tc.m.name(name);
    tc.m.out().lam(x, Binder::Term, body)
}

fn lam_dim(tc: &mut Tc, name: &str, body: Tm) -> Tm {
    let i = tc.m.name(name);
    tc.m.out().lam(i, Binder::Dim, body)
}

/// Infers `term`'s type and packages it as a [`Shaped`] rule with `premises` leading premises
/// followed by `kind.ends()` goal binders.
fn shaped(tc: &mut Tc, cx: Cx, term: Tm, premises: usize, kind: LevelKind) -> Option<Shaped> {
    let whole = tc.infer(cx, term).ok()?;
    Some((
        term,
        whole,
        (0..premises + kind.ends()).map(|j| j < premises).collect(),
    ))
}

/// Extracts `HNat`'s `(hz, hs)` constructors from `Prim.Derive.hlevel_suc`'s type.
fn hnat_cons(tc: &mut Tc) -> Option<(ConId, ConId)> {
    let zero = tc.m.level_nat(0);
    let def = tc.derive_def("hlevel_suc", &[zero])?;
    let ty = tc.m.type_of_reference(def)?;
    let Node::Pi(dom, _) = tc.m.node(ty) else {
        return None;
    };
    let head = tc.m.terms.head_of(dom);
    let Node::Data(d, 0, _) = tc.m.node(head) else {
        return None;
    };
    let hz = tc.m.data(d).first_con;
    Some((hz, ConId(hz.0 + 1)))
}

/// Builds the unary `Prim.Derive.HNat` numeral `k`.
fn hnat(tc: &mut Tc, k: u32) -> Option<Tm> {
    let (hz, hs) = hnat_cons(tc)?;
    let mut t = tc.mk(Node::Con(hz, &[]));
    for _ in 0..k {
        t = tc.mk(Node::Con(hs, &[t]));
    }
    Some(t)
}

/// The `DataId` of `Prim.Derive.Or`, extracted from `Prim.Derive.other_way`'s type.
pub fn or_data_id(tc: &mut Tc) -> Option<DataId> {
    let zero = tc.m.level_nat(0);
    let ow = tc.derive_def("other_way", &[zero])?;
    let ty = tc.m.type_of_reference(ow)?;
    let Node::Pi(_, cod1) = tc.m.node(ty) else {
        return None;
    };
    let Node::Pi(_, cod2) = tc.m.node(cod1) else {
        return None;
    };
    let Node::Pi(dom, _) = tc.m.node(cod2) else {
        return None;
    };
    let head = tc.m.terms.head_of(dom);
    match tc.m.node(head) {
        Node::Data(d, 0, _) => Some(d),
        _ => None,
    }
}

/// Builds the unfolded syntactic type `HLevel(k) ty` in the current context (used by `ext` and `prop_path_p_rule`).
pub fn hlevel_ty(tc: &mut Tc, ty: Tm, k: u32) -> Tm {
    tc.m.deeper();
    if k == 0 {
        let labels = tc.pair().0;
        let ty1 = tc.m.shift(ty, 1);
        let ty3 = tc.m.shift(ty, 3);
        let (x, c) = (tc.index(0), tc.index(1));
        let path = tc.path_type(ty3, x, c);
        let contr_path = pi(tc, "x", ty1, path);
        return tc.mk(Node::RecTy(labels, &[ty, contr_path]));
    }
    let ty1 = tc.m.shift(ty, 1);
    let ty3 = tc.m.shift(ty, 3);
    let (x, y) = (tc.index(1), tc.index(0));
    let path_xy = tc.path_type(ty3, x, y);
    let body = if k == 1 {
        path_xy
    } else {
        hlevel_ty(tc, path_xy, k - 1)
    };
    let inner = pi(tc, "y", ty1, body);
    pi(tc, "x", ty, inner)
}

/// Shape rule (`Across`): `HLevel(k - 1) ty → HLevel(k) ty` for `k >= 3`.
pub fn step_up_rule(tc: &mut Tc, cx: Cx, ty: Val, k: u32) -> Option<Shaped> {
    if k < 3 {
        return None;
    }
    let ty_tm = tc.m.quote(cx, ty);
    let l = tc.kan(cx, ty_tm)?;
    let n = hnat(tc, k - 1)?;
    let f = tc.derive_def("hlevel_suc", &[l])?;
    let term = tc.app(f, &[n, ty_tm]);
    shaped(tc, cx, term, 1, LevelKind::HLevel(k))
}

/// Shape rule (`Across`): `IsProp (C 1) → PathP C a b` for a dependent path goal `PathP C a b`.
pub fn prop_path_p_rule(tc: &mut Tc, cx: Cx, goal: Val) -> Option<Shaped> {
    let (c0, c1, at_0) = tc.ends(goal)?;
    if tc.a_plain_path(cx, goal).is_some() {
        return None;
    }
    let path_p = tc.m.force(goal);
    let (cx_i, i) = tc.m.assume(cx, Val::INTERVAL);
    let run_i = tc.m.run_of(&[i]);
    let fam_i = tc.m.family(path_p, run_i);
    let family = tc.m.quote(cx_i, fam_i);
    let one = tc.m.run_of(&[Val::ONE]);
    let at_1_val = tc.m.family(path_p, one);
    let at_1 = tc.m.quote(cx, at_1_val);
    let l = tc.kan(cx, at_1)?;
    let c0_tm = tc.m.quote_at(cx, c0, at_0);
    let c1_tm = tc.m.quote_at(cx, c1, at_1_val);
    let line = lam_dim(tc, "i", family);
    let p2pp = tc.derive_def("prop→path_p", &[l])?;
    let [line1, c0_1, c1_1] = [line, c0_tm, c1_tm].map(|t| tc.m.shift(t, 1));
    let h = tc.index(0);
    let body = tc.app(p2pp, &[line1, h, c0_1, c1_1]);
    let term = lam_term(tc, "h", body);
    let dom = hlevel_ty(tc, at_1, 1);
    let path_p_tm = tc.path_type(family, c0_tm, c1_tm);
    let cod = tc.m.shift(path_p_tm, 1);
    let rule_ty = pi(tc, "h", dom, cod);
    let whole = tc.m.eval_in(cx.env, rule_ty);
    Some((term, whole, vec![true].into()))
}

/// Shape rule (`Across`): `HLevel(k + 1) A → HLevel(k) (Path A a b)` for `k >= 2`.
pub fn path_down_rule(tc: &mut Tc, cx: Cx, ty: Val, k: u32) -> Option<Shaped> {
    if k < 2 {
        return None;
    }
    let (a, b, base) = tc.a_plain_path(cx, ty)?;
    let base_tm = tc.m.quote(cx, base);
    let a_tm = tc.m.quote_at(cx, a, base);
    let b_tm = tc.m.quote_at(cx, b, base);
    let [a1, b1] = [a_tm, b_tm].map(|t| tc.m.shift(t, 1));
    let h = tc.index(0);
    let body = tc.app(h, &[a1, b1]);
    let term = lam_term(tc, "h", body);
    let ty_tm = tc.m.quote(cx, ty);
    let dom = hlevel_ty(tc, base_tm, k + 1);
    let cod0 = hlevel_ty(tc, ty_tm, k);
    let cod = tc.m.shift(cod0, 1);
    let rule_ty = pi(tc, "h", dom, cod);
    let whole = tc.m.eval_in(cx.env, rule_ty);
    let ends = 2 * k as usize;
    Some((term, whole, (0..=ends).map(|j| j == 0).collect()))
}

/// Shape rule (`Direct`): `HLevel(k) pairs → HLevel(k) ty` for `k >= 3`, via `Prim.Derive.retract_hlevel`.
pub fn retract_rule(
    tc: &mut Tc,
    cx: Cx,
    ty: Val,
    [pairs, to, from, back]: [Tm; 4],
    k: u32,
) -> Option<Shaped> {
    let record = tc.m.quote(cx, ty);
    let levels = [tc.kan(cx, record)?, tc.kan(cx, pairs)?];
    let n = hnat(tc, k)?;
    let f = tc.derive_def("retract_hlevel", &levels)?;
    let [forth, hither] = [1, 0].map(|j| tc.index(j));
    let [record_2, pairs_1, pairs_2, from_1] =
        [(record, 2), (pairs, 1), (pairs, 2), (from, 1)].map(|(t, by)| tc.m.shift(t, by));
    let body = tc.app(f, &[n, record_2, pairs_2, forth, hither, back]);
    let x = tc.m.name("x");
    let there = tc.m.out().pi(x, record, pairs_1);
    let here = tc.m.out().pi(x, pairs_1, record_2);
    let term = tc.m.out().let_in(x, here, from_1, body);
    let term = tc.m.out().let_in(x, there, to, term);
    shaped(tc, cx, term, 1, LevelKind::HLevel(k))
}

/// Shape rule (`Direct`): reduces `HLevel(k) (Id A a b)` or `Discrete (Id A a b)`
/// to `HLevel(k) (Path A a b)` or `Discrete (Path A a b)` via `Prim.Derive.Id_retract` / `retract_discrete`.
pub fn id_retract_rule(tc: &mut Tc, cx: Cx, ty: Val, kind: LevelKind) -> Option<Shaped> {
    let (id_data, id_sort) = tc.sort_id(tc.looks.prim()?.id);
    let forced = tc.m.force(ty);
    let View::Data(d, sort, _, args) = tc.m.view(forced) else {
        return None;
    };
    if (d, sort) != (id_data, id_sort) || args.len() != 3 {
        return None;
    }
    let (a_ty, a, b) = (args.get(0), args.get(1), args.get(2));
    let a_ty_tm = tc.m.quote(cx, a_ty);
    let l = tc.kan(cx, a_ty_tm)?;
    let a_tm = tc.m.quote_at(cx, a, a_ty);
    let b_tm = tc.m.quote_at(cx, b, a_ty);
    let term = match kind {
        LevelKind::HLevel(k) => {
            let n = hnat(tc, k)?;
            let f = tc.derive_def("Id_retract", &[l])?;
            tc.app(f, &[n, a_ty_tm, a_tm, b_tm])
        }
        LevelKind::Discrete => {
            let id_tm = tc.m.quote(cx, forced);
            let a_ty_s = tc.m.shift(a_ty_tm, 1);
            let plain_tm = tc.path_type(a_ty_s, a_tm, b_tm);
            let i2p = tc.derive_def("id_to_path", &[l])?;
            let p2i = tc.derive_def("path_to_id", &[l])?;
            let ipi = tc.derive_def("id_path_id", &[l])?;
            let to = tc.app(i2p, &[a_ty_tm, a_tm, b_tm]);
            let from = tc.app(p2i, &[a_ty_tm, a_tm, b_tm]);
            let h = tc.app(ipi, &[a_ty_tm, a_tm, b_tm]);
            let f = tc.derive_def("retract_discrete", &[l, l])?;
            tc.app(f, &[id_tm, plain_tm, to, from, h])
        }
    };
    shaped(tc, cx, term, 1, kind)
}

/// Shape rule (`Direct`): reduces `HLevel(k) (PathP C a b)` to `HLevel(k) (Path (C 1) (coe 0 1 C a) b)` for any `k >= 0`.
pub fn path_p_retract_rule(tc: &mut Tc, cx: Cx, path_p: Val, k: u32) -> Option<Shaped> {
    let (c0, c1, at_0) = tc.ends(path_p)?;
    let path_p = tc.m.force(path_p);
    let (cx_i, i) = tc.m.assume(cx, Val::INTERVAL);
    let run_i = tc.m.run_of(&[i]);
    let fam_i = tc.m.family(path_p, run_i);
    let family = tc.m.quote(cx_i, fam_i);
    let one = tc.m.run_of(&[Val::ONE]);
    let at_1_val = tc.m.family(path_p, one);
    let at_1 = tc.m.quote(cx, at_1_val);
    let l = tc.kan(cx, at_1)?;
    let c0_tm = tc.m.quote_at(cx, c0, at_0);
    let c1_tm = tc.m.quote_at(cx, c1, at_1_val);
    let line = lam_dim(tc, "i", family);
    let n = hnat(tc, k)?;
    let f = tc.derive_def("PathP_retract", &[l])?;
    let term = tc.app(f, &[n, line, c0_tm, c1_tm]);
    shaped(tc, cx, term, 1, LevelKind::HLevel(k))
}

/// Shape rule (`Direct`): `((x : A) → HLevel(k) (B x)) → HLevel(k) ((x : A) → B x)` for `k >= 3`.
pub fn pi_rule(tc: &mut Tc, cx: Cx, pi_val: Val, k: u32) -> Option<Shaped> {
    if k < 3 {
        return None;
    }
    let (dom_val, pi_val) = tc.term_pi(pi_val)?;
    let dom_tm = tc.m.quote(cx, dom_val);
    let (cx_x, x) = tc.m.assume(cx, dom_val);
    let cod_val = tc.m.pi_cod(pi_val, x);
    let cod_tm = tc.m.quote(cx_x, cod_val);
    let l_a = tc.kan(cx, dom_tm)?;
    let l_b = tc.kan(cx_x, cod_tm)?;
    let n = hnat(tc, k)?;
    let f = tc.derive_def("Π_hlevel", &[l_a, l_b])?;
    let b_lam = lam_term(tc, "x", cod_tm);
    let term = tc.app(f, &[n, dom_tm, b_lam]);
    shaped(tc, cx, term, 1, LevelKind::HLevel(k))
}

/// Shape rule (`Direct`): `HLevel(k) A → ((x : A) → HLevel(k) (B x)) → HLevel(k) ((x : A) × B x)` for `k >= 3`.
pub fn sigma_rule(tc: &mut Tc, cx: Cx, sigma_val: Val, k: u32) -> Option<Shaped> {
    if k < 3 {
        return None;
    }
    let (at, fields, _) = tc.m.record_fields(sigma_val)?;
    if fields.len() != 2 {
        return None;
    }
    let a_val = tc.m.eval_in(at, fields[0]);
    let a_tm = tc.m.quote(cx, a_val);
    let (cx_x, x) = tc.m.assume(cx, a_val);
    let b_val = tc.m.eval_with(at, &[x], fields[1]);
    let b_tm = tc.m.quote(cx_x, b_val);
    let l_a = tc.kan(cx, a_tm)?;
    let l_b = tc.kan(cx_x, b_tm)?;
    let n = hnat(tc, k)?;
    let f = tc.derive_def("Σ_hlevel", &[l_a, l_b])?;
    let b_lam = lam_term(tc, "x", b_tm);
    let term = tc.app(f, &[n, a_tm, b_lam]);
    shaped(tc, cx, term, 2, LevelKind::HLevel(k))
}

/// Shape rule (`Direct`): `HLevel(k) A → HLevel(k) B → HLevel(k) (Or A B)` for `k >= 3`.
pub fn or_rule(tc: &mut Tc, cx: Cx, or_val: Val, k: u32) -> Option<Shaped> {
    if k < 3 {
        return None;
    }
    let forced = tc.m.force(or_val);
    let View::Data(d, 0, _, args) = tc.m.view(forced) else {
        return None;
    };
    if Some(d) != or_data_id(tc) || args.len() != 2 {
        return None;
    }
    let (a_val, b_val) = (args.get(0), args.get(1));
    let a_tm = tc.m.quote(cx, a_val);
    let b_tm = tc.m.quote(cx, b_val);
    let l = tc.kan(cx, a_tm)?;
    let n = hnat(tc, k - 2)?;
    let f = tc.derive_def("Or_hlevel", &[l])?;
    let term = tc.app(f, &[n, a_tm, b_tm]);
    shaped(tc, cx, term, 2, LevelKind::HLevel(k))
}
