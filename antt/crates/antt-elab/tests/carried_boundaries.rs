// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holes carry their boundary through records, tuples/Σ-types, record updates, data constructors,
//! and `hcom`/`com` caps and tubes (including outer target faces and later sibling tubes).

use antt_elab::report::Goal;
use antt_elab::session::{CheckOptions, check_file_with};

fn goals_of(text: &str, decl_name: &str) -> Vec<Goal> {
    let text = text.to_owned();
    let decl_name = decl_name.to_owned();
    antt_terms::with_large_stack(move |stack| {
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let decl = checked
            .decls
            .iter()
            .find(|d| d.name == decl_name)
            .unwrap_or_else(|| {
                panic!(
                    "declaration `{decl_name}` not found (stopped: {:?})",
                    checked.stopped
                )
            });
        assert!(
            decl.errors.is_empty(),
            "unexpected errors in `{decl_name}`: {:?}",
            decl.errors
        );
        decl.goals.clone()
    })
}

fn boundary_pairs(goal: &Goal) -> Vec<(String, String)> {
    goal.boundary
        .iter()
        .map(|f| {
            let rhs = f.term.as_ref().map(|t| t.glued.clone()).unwrap_or_default();
            (f.face.clone(), rhs)
        })
        .collect()
}

fn assert_has_face(faces: &[(String, String)], face: &str, want_rhs: &str) {
    assert!(
        faces.iter().any(|(f, t)| f == face && t == want_rhs),
        "expected face `{face} ↦ {want_rhs}`, got: {faces:?}"
    );
}

#[test]
fn tuples_and_dependent_sigma_carry_projected_boundaries() {
    let text = r#"
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

data T² : Type 0 where
  point : T²
  line₁ : (i : 𝕀) → T² [ i = 0 ↦ point | i = 1 ↦ point ]
  line₂ : (j : 𝕀) → T² [ j = 0 ↦ point | j = 1 ↦ point ]
  square : (i j : 𝕀) → T² [ i = 0 ↦ line₂ j | i = 1 ↦ line₂ j | j = 0 ↦ line₁ i | j = 1 ↦ line₁ i ]

t2c : T² → S¹ × S¹
t2c point = (base, base)
t2c (line₁ i) = (loop i, base)
t2c (line₂ j) = (base, loop j)
t2c (square i j) = ({!  !}, {!  !})

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Singl : (A : Type 0) → A → Type 0
Singl A x = (y : A) × Path A x y

singl_contract : (A : Type 0) (x y : A) (p : Path A x y)
  → Path (Singl A x) (x, λ _. x) (y, p)
singl_contract A x y p = λ i. ({!  !}, {!  !})
"#;

    let t2c_goals = goals_of(text, "t2c");
    assert_eq!(t2c_goals.len(), 2);
    let fst = boundary_pairs(&t2c_goals[0]);
    assert_has_face(&fst, "i = 0", "base");
    assert_has_face(&fst, "i = 1", "base");
    assert_has_face(&fst, "j = 0", "loop i");
    assert_has_face(&fst, "j = 1", "loop i");

    let snd = boundary_pairs(&t2c_goals[1]);
    assert_has_face(&snd, "i = 0", "loop j");
    assert_has_face(&snd, "i = 1", "loop j");
    assert_has_face(&snd, "j = 0", "base");
    assert_has_face(&snd, "j = 1", "base");

    let dep_goals = goals_of(text, "singl_contract");
    assert_eq!(dep_goals.len(), 2);
    let dep_fst = boundary_pairs(&dep_goals[0]);
    assert_has_face(&dep_fst, "i = 0", "x");
    assert_has_face(&dep_fst, "i = 1", "y");
    let dep_snd = boundary_pairs(&dep_goals[1]);
    assert_has_face(&dep_snd, "i = 0", "λ x'. x");
    assert_has_face(&dep_snd, "i = 1", "p");
}

#[test]
fn records_dependent_records_and_updates_carry_projected_boundaries() {
    let text = r#"
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

record Pair : Type 0 where
  fst : S¹
  snd : S¹

rec_var : (r : Pair) → Path Pair r r
rec_var r = λ i. record { fst = {!  !}; snd = {!  !} }

rec_update : (r : Pair) → Path Pair r r
rec_update r = λ i. record r { fst = {!  !} }

record DepRec : Type 0 where
  pt : S¹
  lp : Path S¹ pt base

dep_rec : Path DepRec (record { pt = base; lp = λ _. base }) (record { pt = base; lp = λ _. base })
dep_rec = λ i. record { pt = {!  !}; lp = {!  !} }
"#;

    let rec_goals = goals_of(text, "rec_var");
    assert_eq!(rec_goals.len(), 2);
    let f0 = boundary_pairs(&rec_goals[0]);
    assert_has_face(&f0, "i = 0", "r.fst");
    assert_has_face(&f0, "i = 1", "r.fst");
    let f1 = boundary_pairs(&rec_goals[1]);
    assert_has_face(&f1, "i = 0", "r.snd");
    assert_has_face(&f1, "i = 1", "r.snd");

    let upd_goals = goals_of(text, "rec_update");
    assert_eq!(upd_goals.len(), 1);
    let uf = boundary_pairs(&upd_goals[0]);
    assert_has_face(&uf, "i = 0", "r.fst");
    assert_has_face(&uf, "i = 1", "r.fst");

    let dep_goals = goals_of(text, "dep_rec");
    assert_eq!(dep_goals.len(), 2);
    let dp0 = boundary_pairs(&dep_goals[0]);
    assert_has_face(&dp0, "i = 0", "base");
    assert_has_face(&dp0, "i = 1", "base");
    let dp1 = boundary_pairs(&dep_goals[1]);
    assert_has_face(&dp1, "i = 0", "λ x. base");
    assert_has_face(&dp1, "i = 1", "λ x. base");
}

#[test]
fn data_constructors_carry_matching_field_boundaries() {
    let text = r#"
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Either (A B : Type 0) : Type 0 where
  inl : A → Either A B
  inr : B → Either A B

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

nat_suc : (n : ℕ) → Path ℕ (suc n) (suc n)
nat_suc n = λ i. suc {!  !}

either_inl : (A B : Type 0) (x y : A) → Path (Either A B) (inl x) (inl y)
either_inl A B x y = λ i. inl {!  !}
"#;

    let nat_goals = goals_of(text, "nat_suc");
    assert_eq!(nat_goals.len(), 1);
    let nf = boundary_pairs(&nat_goals[0]);
    assert_has_face(&nf, "i = 0", "n");
    assert_has_face(&nf, "i = 1", "n");

    let inl_goals = goals_of(text, "either_inl");
    assert_eq!(inl_goals.len(), 1);
    let ef = boundary_pairs(&inl_goals[0]);
    assert_has_face(&ef, "i = 0", "x");
    assert_has_face(&ef, "i = 1", "y");
}

#[test]
fn hcom_and_com_carry_targets_siblings_and_cap_faces() {
    let text = r#"
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev conn : (A : Type 0) (x y : A) (p : Path A x y) (i j : 𝕀)
  → A [ i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j ]
conn A x y p = λ i j. hcom 0 j x [ i = 0 ↦ _. x | i = 1 ↦ k. p k ]

-- 1. Tube sees cap (k=0), outer target (k=1), earlier tube (j=0), AND later tube (j=1)
hcom_tube : (A : Type 0) (x y : A) (p : Path A x y) (i j : 𝕀)
  → A [ i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j | j = 1 ↦ p i ]
hcom_tube A x y p = λ i j. hcom 0 1 x
  [ i = 0 ↦ k. x
  | j = 0 ↦ k. x
  | i = 1 ↦ k. {!  !}
  | j = 1 ↦ k. conn A x y p k i
  ]

-- 2. Cap sees filled tubes at r=0 AND r=s target face (j=0) for symbolic hcom 0 j
hcom_cap : (A : Type 0) (x y : A) (p : Path A x y) (i j : 𝕀)
  → A [ i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j ]
hcom_cap A x y p = λ i j. hcom 0 j {!  !}
  [ i = 0 ↦ k. x
  | i = 1 ↦ k. p k
  ]

-- 3. Nested symbolic hcom carries diagonal target m = j (both cap k=0 and inherited outer target k=1)
hcom_nested : (A : Type 0) (x y : A) (p : Path A x y) (i j : 𝕀)
  → A [ i = 0 ↦ x | j = 0 ↦ x | i = 1 ↦ p j | j = 1 ↦ p i ]
hcom_nested A x y p = λ i j. hcom 0 1 x
  [ i = 0 ↦ k. x
  | j = 0 ↦ k. x
  | i = 1 ↦ k. hcom 0 j x
      [ k = 0 ↦ m. {!  !}
      | k = 1 ↦ m. {!  !}
      ]
  | j = 1 ↦ k. conn A x y p k i
  ]

-- 4. com carries outer target face on tube
com_tube : (A : 𝕀 → Type 0) (a : A 0) (b : A 1) (p : (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]) (k : 𝕀)
  → A 1 [ k = 0 ↦ b | k = 1 ↦ b ]
com_tube A a b p = λ k. com 0 1 (i. A i) a
  [ k = 0 ↦ i. {!  !}
  | k = 1 ↦ i. p i
  ]
"#;

    let tube_goals = goals_of(text, "hcom_tube");
    assert_eq!(tube_goals.len(), 1);
    let tf = boundary_pairs(&tube_goals[0]);
    assert_has_face(&tf, "k = 0", "x");
    assert_has_face(&tf, "k = 1", "p j");
    assert_has_face(&tf, "j = 0", "x");
    assert_has_face(&tf, "j = 1", "conn A x y p k 1");

    let cap_goals = goals_of(text, "hcom_cap");
    assert_eq!(cap_goals.len(), 1);
    let cf = boundary_pairs(&cap_goals[0]);
    assert_has_face(&cf, "i = 0", "x");
    assert_has_face(&cf, "i = 1", "x");
    assert_has_face(&cf, "j = 0", "x");

    let nested_goals = goals_of(text, "hcom_nested");
    assert_eq!(nested_goals.len(), 2);
    let nk0 = boundary_pairs(&nested_goals[0]);
    assert_has_face(&nk0, "m = 0", "x");
    assert_has_face(&nk0, "j = m", "x");
    let nk1 = boundary_pairs(&nested_goals[1]);
    assert_has_face(&nk1, "m = 0", "x");
    assert_has_face(&nk1, "j = m", "p j");

    let com_goals = goals_of(text, "com_tube");
    assert_eq!(com_goals.len(), 1);
    let cmf = boundary_pairs(&com_goals[0]);
    assert_has_face(&cmf, "i = 0", "a");
    assert_has_face(&cmf, "i = 1", "b");
}

#[test]
fn probes_inside_tuples_and_hcom_tubes_fit_or_refuse_as_expected() {
    let text = r#"
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]

data T² : Type 0 where
  point : T²
  line₁ : (i : 𝕀) → T² [ i = 0 ↦ point | i = 1 ↦ point ]
  line₂ : (j : 𝕀) → T² [ j = 0 ↦ point | j = 1 ↦ point ]
  square : (i j : 𝕀) → T² [ i = 0 ↦ line₂ j | i = 1 ↦ line₂ j | j = 0 ↦ line₁ i | j = 1 ↦ line₁ i ]

t2c_ok : T² → S¹ × S¹
t2c_ok point = (base, base)
t2c_ok (line₁ i) = (loop i, base)
t2c_ok (line₂ j) = (base, loop j)
t2c_ok (square i j) = ({! loop i !}, {! loop j !})

t2c_bad : T² → S¹ × S¹
t2c_bad point = (base, base)
t2c_bad (line₁ i) = (loop i, base)
t2c_bad (line₂ j) = (base, loop j)
t2c_bad (square i j) = ({! base !}, {! loop j !})

hcom_probe_ok : (A : Type 0) (x : A) (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ x ]
hcom_probe_ok A x = λ i. hcom 0 1 x [ i = 0 ↦ _. {! x !} | i = 1 ↦ _. x ]

hcom_probe_bad : (A : Type 0) (x y : A) (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ x ]
hcom_probe_bad A x y = λ i. hcom 0 1 x [ i = 0 ↦ _. {! y !} | i = 1 ↦ _. x ]
"#;

    let ok_goals = goals_of(text, "t2c_ok");
    assert_eq!(ok_goals.len(), 2);
    assert!(ok_goals[0].probe.as_ref().is_some_and(|p| p.fits));
    assert!(ok_goals[1].probe.as_ref().is_some_and(|p| p.fits));

    let bad_goals = goals_of(text, "t2c_bad");
    assert_eq!(bad_goals.len(), 2);
    assert!(
        bad_goals[0].probe.as_ref().is_some_and(|p| !p.fits),
        "expected wrong boundary probe `base` in first component to be refused, got: {:?}",
        bad_goals[0].probe
    );

    let hok = goals_of(text, "hcom_probe_ok");
    assert_eq!(hok.len(), 1);
    assert!(hok[0].probe.as_ref().is_some_and(|p| p.fits));

    let hbad = goals_of(text, "hcom_probe_bad");
    assert_eq!(hbad.len(), 1);
    assert!(
        hbad[0].probe.as_ref().is_some_and(|p| !p.fits),
        "expected wrong boundary probe `y` in hcom tube to be refused, got: {:?}",
        hbad[0].probe
    );
}

#[test]
fn vin_box_and_degenerate_hcom_carry_boundaries() {
    let text = r#"
vin_holes : (A B : Type 0) (e : Prim.Equiv {0} A B) (a : A) (j i : 𝕀)
  → V i A B e [ j = 0 ↦ vin i a (e.0 a) ]
vin_holes A B e a = λ j i. vin i {!  !} {!  !}

vin_b_sees_a : (A B : Type 0) (e : Prim.Equiv {0} A B) (a : A) (j i : 𝕀)
  → V i A B e [ j = 0 ↦ vin i a (e.0 a) ]
vin_b_sees_a A B e a = λ j i. vin i a {!  !}

box_holes : (A : Type 0) (u : A) (i j : 𝕀)
  → hcom 0 1 A [ i = 0 ↦ _. A ] [ j = 0 ↦ ([ i = 0 ↦ u ], coe 1 0 (_. A) u) ]
box_holes A u = λ i j. ([ i = 0 ↦ u ], {!  !})

box_side_hole : (A : Type 0) (u : A) (i j : 𝕀)
  → hcom 0 1 A [ i = 0 ↦ _. A ] [ j = 0 ↦ ([ i = 0 ↦ u ], coe 1 0 (_. A) u) ]
box_side_hole A u = λ i j. ([ i = 0 ↦ {!  !} ], coe 1 0 (_. A) u)

hcom_degen : (A : Type 0) (x : A) (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ x ]
hcom_degen A x = λ i. hcom 0 0 {!  !} [ i = 0 ↦ _. x ]
"#;

    // `vin`: `a` (under i=0) inherits `j = 0 ↦ a`; `b` projects `j = 0 ↦ e.0 a` via `VProj`
    // and harvests `i = 0 ↦ e.0 (?0 ...)` referencing the first hole.
    let vg = goals_of(text, "vin_holes");
    assert_eq!(vg.len(), 2);
    let va = boundary_pairs(&vg[0]);
    let vb = boundary_pairs(&vg[1]);
    assert_has_face(&va, "j = 0", "a");
    assert_has_face(&vb, "j = 0", "e.0 a");
    assert!(
        vb.iter()
            .any(|(f, rhs)| f == "i = 0" && rhs.starts_with("e.0 (?0")),
        "expected `vin_holes` second hole to harvest `i = 0 ↦ e.0 (?0 ...)`, got: {vb:?}"
    );

    // `vin` with concrete `a`: waiting constraint harvesting discovers `i = 0 ↦ e.0 a` on `b`.
    let vbg = goals_of(text, "vin_b_sees_a");
    assert_eq!(vbg.len(), 1);
    let vbf = boundary_pairs(&vbg[0]);
    assert_has_face(&vbf, "j = 0", "e.0 a");
    assert_has_face(&vbf, "i = 0", "e.0 a");

    // `box` cap: `Carried::Cap` projects `j = 0 ↦ coe 1 0 ...`, and waiting constraint harvesting discovers `i = 0`.
    let bg = goals_of(text, "box_holes");
    assert_eq!(bg.len(), 1);
    let bf = boundary_pairs(&bg[0]);
    assert!(
        bf.iter()
            .any(|(f, rhs)| f == "j = 0" && rhs.contains("coe 1 0")),
        "expected cap hole to project `j = 0 ↦ coe 1 0 ...`, got: {bf:?}"
    );
    assert!(
        bf.iter()
            .any(|(f, rhs)| f == "i = 0" && rhs.contains("coe 1 0")),
        "expected cap hole to harvest `i = 0 ↦ coe 1 0 ...` from box side, got: {bf:?}"
    );

    // `box` side: carries outer `j = 0 ↦ u`.
    let bsg = goals_of(text, "box_side_hole");
    assert_eq!(bsg.len(), 1);
    let bsf = boundary_pairs(&bsg[0]);
    assert_has_face(&bsf, "j = 0", "u");

    // Degenerate `hcom 0 0`: `HcomTarget` carries outer faces when `r = s` (`eq = ⊤`).
    let dg = goals_of(text, "hcom_degen");
    assert_eq!(dg.len(), 1);
    let df = boundary_pairs(&dg[0]);
    assert_has_face(&df, "i = 0", "x");
    assert_has_face(&df, "i = 1", "x");
}

#[test]
fn waiting_constraint_harvesting_covers_standalone_let_sub_diagonal_and_cof() {
    let text = r#"
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

-- 1. Standalone: hole has plain type `A` under `i : 𝕀`, but later components impose `?0[0] = x` and `?0[1] = y`.
standalone : (A : Type 0) (x y : A)
  → (f : (i : 𝕀) → A [ ]) × Path A (f 0) x × Path A (f 1) y
standalone A x y = (λ i. {!  !}, λ _. x, λ _. y)

-- 2. Let-binding in scope: `Ren::own` reads through `let` without allocating blanks during `tell_later`.
axiom step : {A : Type 0} → A → A
with_let : (A : Type 0) (x y : A)
  → (f : (i : 𝕀) → A [ ]) × Path A (f 0) (step x) × Path A (f 1) y
with_let A x y = let u = step x in (λ i. {!  !}, λ _. u, λ _. y)

-- 3. `Sub`-typed hole constrained via `out_s` (`f 1 : A`): `own_clauses` avoids duplicating `i = 0`.
sub_hole : (A : Type 0) (x y : A) → A
sub_hole A x y =
  let f : (i : 𝕀) → (A [ i = 0 ↦ x ]) = λ i. {!  !} in
  let eq : Path A (f 1) y = λ _. y in
  x

-- 4. Diagonal equation: `?b k k = p k` harvests `i = j ↦ p i` (or `j = i ↦ p j`).
diagonal : (A : Type 0) (p : (k : 𝕀) → A [ ]) → A
diagonal A p =
  let f : (i j : 𝕀) → A [ ] = λ i j. {!  !} in
  let eq : (k : 𝕀) → Path A (f k k) (p k) = λ k _. p k in
  p 0

-- 5. Cofibration argument `φ = ⊤` harvested from `?b (0 = 0) = x`.
cof_harvest : (A : Type 0) (x : A) → A
cof_harvest A x =
  let f : (φ : 𝔽) → A = λ φ. {!  !} in
  let eq : Path A (f (0 = 0)) x = λ _. x in
  x
"#;

    let gs = goals_of(text, "standalone");
    assert_eq!(gs.len(), 1);
    let faces = boundary_pairs(&gs[0]);
    assert_has_face(&faces, "i = 0", "x");
    assert_has_face(&faces, "i = 1", "y");

    let lg = goals_of(text, "with_let");
    assert_eq!(lg.len(), 1);
    let lf = boundary_pairs(&lg[0]);
    assert_has_face(&lf, "i = 0", "u");
    assert_has_face(&lf, "i = 1", "y");

    let sg = goals_of(text, "sub_hole");
    assert_eq!(sg.len(), 1);
    let sf = boundary_pairs(&sg[0]);
    assert_has_face(&sf, "i = 0", "x");
    assert_has_face(&sf, "i = 1", "y");
    assert_eq!(
        sf.iter().filter(|(f, _)| f == "i = 0").count(),
        1,
        "outermost Sub face should not be duplicated: {sf:?}"
    );

    let dg = goals_of(text, "diagonal");
    assert_eq!(dg.len(), 1);
    let df = boundary_pairs(&dg[0]);
    assert!(
        df.iter()
            .any(|(f, rhs)| (f == "i = j" || f == "j = i") && (rhs == "p i" || rhs == "p j")),
        "expected diagonal face `i = j ↦ p i`, got: {df:?}"
    );

    let cg = goals_of(text, "cof_harvest");
    assert_eq!(cg.len(), 1);
    let cf = boundary_pairs(&cg[0]);
    assert_has_face(&cf, "φ", "x");
}

#[test]
fn unfold_coexists_with_holes_and_com_carries_cap_and_siblings() {
    let text = r#"
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

id_a : {A : Type 0} → A → A
id_a x = x

-- `unfold … in` directly in a dependent Σ field alongside a hole must not receive hole-only `Carried::Proj` faces.
unfold_in_tuple : (A : Type 0) (B : A → Type 0) (x : A) (b : B x)
  → Path ((a : A) × B a) (x, b) (x, b)
unfold_in_tuple A B x b = λ i. ({!  !}, unfold id_a in id_a b)

-- `unfold … in` directly in an `hcom` cap alongside tube holes must not receive hole-only `Carried::HcomCap` faces.
unfold_in_hcom : (A : Type 0) (x : A) (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ x ]
unfold_in_hcom A x = λ i. hcom 0 1 (unfold id_a in id_a x)
  [ i = 0 ↦ k. {!  !}
  | i = 1 ↦ k. {!  !}
  ]

-- `com` carries cap face, sibling tube faces, and outer target face.
com_cap_and_siblings : (A : 𝕀 → Type 0) (a : A 0) (b : A 1)
  (p : (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]) (k j : 𝕀)
  → A j [ k = 0 ↦ p j | k = 1 ↦ p j | j = 0 ↦ a ]
com_cap_and_siblings A a b p = λ k j. com 0 j (i. A i) {!  !}
  [ k = 0 ↦ i. {!  !}
  | k = 1 ↦ i. p i
  ]

-- Symbolic `hcom` tube with already-entailed face (`i = 0` inside `i = 0`) does not grab an enclosing branch clause.
top_tube_under_branch : (A : Type 0) (x : A) (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ x ]
top_tube_under_branch A x = λ i. hcom 0 1 x
  [ i = 0 ↦ j. hcom 0 1 x [ i = 0 ↦ k. {!  !} ]
  | i = 1 ↦ _. x
  ]
"#;

    let ug = goals_of(text, "unfold_in_tuple");
    assert_eq!(ug.len(), 1);
    let uf = boundary_pairs(&ug[0]);
    assert_has_face(&uf, "i = 0", "x");
    assert_has_face(&uf, "i = 1", "x");

    let uhg = goals_of(text, "unfold_in_hcom");
    assert_eq!(uhg.len(), 2);
    let uhf = boundary_pairs(&uhg[0]);
    assert_has_face(&uhf, "k = 1", "x");

    let cg = goals_of(text, "com_cap_and_siblings");
    assert_eq!(cg.len(), 2);
    let c_cap = boundary_pairs(&cg[0]);
    assert_has_face(&c_cap, "k = 1", "a");
    assert_has_face(&c_cap, "j = 0", "a");
    let c_tube = boundary_pairs(&cg[1]);
    assert_has_face(&c_tube, "j = i", "p j");

    let tg = goals_of(text, "top_tube_under_branch");
    assert_eq!(tg.len(), 1);
    let tf = boundary_pairs(&tg[0]);
    assert_has_face(&tf, "k = 0", "x");
    assert_has_face(&tf, "j = 0 ∧ k = 1", "x");
    assert_has_face(&tf, "j = 1 ∧ k = 1", "x");
}
