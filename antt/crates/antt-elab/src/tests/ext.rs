// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! End-to-end tests for the cubical `ext` tactic (`ext`, `ext t`, `ext by L`, `ext by L t`).

use crate::elab::forms::ext::Finding;
use crate::session::{Status, check_file};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

record Ring : Type 1 where
  carrier : Type 0
  is-set : IsSet carrier
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier

record RingHom (R S : Ring) : Type 0 where
  fun : R.carrier → S.carrier
  pres-zero : fun R.zero ≡ S.zero
  pres-one : fun R.one ≡ S.one
  pres-add : (x y : R.carrier) → fun (R.add x y) ≡ S.add (fun x) (fun y)
  pres-mul : (x y : R.carrier) → fun (R.mul x y) ≡ S.mul (fun x) (fun y)

record HProp : Type 1 where
  ty : Type 0
  prop : IsProp ty

record HSet : Type 1 where
  ty : Type 0
  set : IsSet ty

record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  hom-set : (x y : Ob) → IsSet (Hom x y)
  id : (x : Ob) → Hom x x
  comp : {x y z : Ob} → Hom y z → Hom x y → Hom x z

record Functor (C D : Cat) : Type 0 where
  ob : C.Ob → D.Ob
  map : (x y : C.Ob) → C.Hom x y → D.Hom (ob x) (ob y)
  map-id : (x : C.Ob) → map x x (C.id x) ≡ D.id (ob x)
  map-comp : (x y z : C.Ob) (g : C.Hom y z) (f : C.Hom x y) → map x z (C.comp g f) ≡ D.comp (map y z g) (map x y f)

record OnlyProps (A : Type 0) : Type 0 where
  u : Unit {0}
  p : IsProp A

record Nested (A : Type 0) : Type 0 where
  val : ℕ
  meta : OnlyProps A

record Iso (A B : Type 0) : Type 0 where
  to : A → B
  from : B → A
  rinv : (b : B) → to (from b) ≡ b
  linv : (a : A) → from (to a) ≡ a

axiom ua : {A B : Type 0} → Equiv A B → Path (Type 0) A B
axiom isoToEquiv : {A B : Type 0} → Iso A B → Equiv A B
axiom HProp-ext : {P Q : HProp} → (P.ty → Q.ty) → (Q.ty → P.ty) → Path HProp P Q
";

fn check_decl(decls: &str) -> (Status, String, Option<Finding>) {
    let src = format!("{PRE}\n{decls}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "stopped: {:?}", c.stopped);
        let d = c.decls.last().expect("a declaration");
        let said = d
            .errors
            .first()
            .map(|e| e.plain_words())
            .unwrap_or_default();
        let finding = d.errors.first().and_then(|e| {
            e.message
                .matter()
                .and_then(|m| m.by_a_tactic())
                .and_then(|by| by.as_a::<Finding>())
                .cloned()
        });
        (d.status, said, finding)
    })
}

#[test]
fn ext_functions_records_and_prop_dropping() {
    for (name, decl) in [
        // Cubical Π extensionality
        (
            "funext",
            "t : (A B : Type 0) (f g : A → B) → ((x : A) → f x ≡ g x) → f ≡ g\nt A B f g h = ext h",
        ),
        (
            "funext-nested",
            "t : (A B C : Type 0) (f g : A → B → C) → ((x : A) (y : B) → f x y ≡ g x y) → f ≡ g\nt A B C f g h = ext h",
        ),
        (
            "funext-leading-pi",
            "t : (A B : Type 0) (f g : A → B) → ((x : A) → f x ≡ g x) → (u : Unit {0}) → f ≡ g\nt A B f g h = ext (λ _ x. h x)",
        ),
        (
            "funext-refl",
            "t : (A : Type 0) (f : A → A) → (λ x. f x) ≡ f\nt A f = ext",
        ),
        // Dependent-domain PathP over Π via fun_ext_dep; apply h explicitly so the inferred type of p must agree with PathP A a b.
        (
            "funext-dep",
            "t : (A : 𝕀 → Type 0) (B : (i : 𝕀) → A i → Type 0) (f : (x : A 0) → B 0 x) (g : (x : A 1) → B 1 x) → ((x₀ : A 0) (x₁ : A 1) (p : PathP A x₀ x₁) → PathP (λ i. B i (p i)) (f x₀) (g x₁)) → PathP (λ i. (x : A i) → B i x) f g\nt A B f g h = ext λ a b p. h a b p",
        ),
        // Proposition short-circuiting (including under binders!)
        ("prop-unit", "t : (x y : Unit {0}) → x ≡ y\nt x y = ext"),
        (
            "prop-isprop",
            "t : (A : Type 0) (p q : IsProp A) → p ≡ q\nt A p q = ext",
        ),
        (
            "prop-isset",
            "t : (A : Type 0) (p q : IsSet A) → p ≡ q\nt A p q = ext",
        ),
        (
            "prop-iscontr",
            "t : (A : Type 0) (c₁ c₂ : IsContr A) → c₁ ≡ c₂\nt A c₁ c₂ = ext",
        ),
        (
            "prop-under-pi-hyp",
            "t : (A : Type 0) (f g : IsProp A → A) → f ≡ g\nt A f g = ext",
        ),
        (
            "prop-only-props-record",
            "t : (A : Type 0) (u v : OnlyProps A) → u ≡ v\nt A u v = ext",
        ),
        // Equiv: automatically drops `is_equiv : (b : B) → IsContr (Fiber ...)` via hlevel!
        (
            "equiv-ext",
            "t : (A B : Type 0) (e₁ e₂ : Equiv A B) → ((x : A) → e₁.0 x ≡ e₂.0 x) → e₁ ≡ e₂\nt A B e₁ e₂ h = ext h",
        ),
        (
            "equiv-ext-refl",
            "t : (A B : Type 0) (e : Equiv A B) → e ≡ e\nt A B e = ext",
        ),
        // RingHom: drops all 4 equation fields automatically via `S.is-set`!
        (
            "ring-hom-ext",
            "t : (R S : Ring) (f g : RingHom R S) → ((x : R.carrier) → f.fun x ≡ g.fun x) → f ≡ g\nt R S f g h = ext h",
        ),
        // Nested records: drops `meta : OnlyProps A` completely!
        (
            "nested-record-ext",
            "t : (A : Type 0) (u v : Nested A) → u.val ≡ v.val → u ≡ v\nt A u v p = ext p",
        ),
        // Flat Σ-type with propositional second component collapses to first component!
        (
            "sigma-prop-drop",
            "t : (A : Type 0) (P : A → Type 0) → ((x : A) → IsProp (P x)) → (u v : (x : A) × P x) → u.0 ≡ v.0 → u ≡ v\nt A P hP u v p = ext p",
        ),
        // Multi-field dependent Functor: drops `map-id` and `map-comp` automatically via `D.hom-set`!
        (
            "functor-ext",
            "t : (C D : Cat) (F G : Functor C D) (p : (x : C.Ob) → F.ob x ≡ G.ob x) (q : (x y : C.Ob) (f : C.Hom x y) → PathP (λ i. D.Hom (p x i) (p y i)) (F.map x y f) (G.map x y f)) → F ≡ G\nt C D F G p q = ext (p, q)",
        ),
        // Plain pair of two data fields -> reduces to pair of paths
        (
            "pair-data",
            "t : (a b c d : ℕ) → a ≡ c → b ≡ d → Path (ℕ × ℕ) (a, b) (c, d)\nt a b c d p q = ext (p, q)",
        ),
        // `Id` field in a Σ-type is automatically dropped via `Id` h-level closure
        (
            "sigma-id-drop",
            "t : (k : ℕ) (u v : (n : ℕ) × Id ℕ n k) → u.0 ≡ v.0 → u ≡ v\nt k u v p = ext p",
        ),
        // Record with a `Π → HProp` field drops dependent propositional fields using `(y.low n).prop` automatically
        (
            "pi-record-field-drop",
            "record Cut : Type 1 where\n  low : ℕ → HProp\n  mono : (n : ℕ) → (low n).ty → (low n).ty\n\nt : (x y : Cut) → ((n : ℕ) → (x.low n).ty ≡ (y.low n).ty) → x ≡ y\nt x y h = ext h",
        ),
        // Local variable named `by` still works with `ext t`!
        (
            "var-named-by",
            "t : (A B : Type 0) (f g : A → B) (by : (x : A) → f x ≡ g x) → f ≡ g\nt A B f g by = ext by",
        ),
        // Bare unparenthesized lambda directly after `ext`
        (
            "bare-lambda",
            "t : (A B : Type 0) (f g : A → B) → ((x : A) → f x ≡ g x) → f ≡ g\nt A B f g h = ext λ x. h x",
        ),
    ] {
        let (status, said, _) = check_decl(decl);
        assert_eq!(status, Status::Admitted, "{name}: {said}");
    }
}

#[test]
fn ext_custom_lemmas_and_chaining() {
    for (name, decl) in [
        // Single custom extensionality lemma `ua`
        (
            "ua-direct",
            "t : (A B : Type 0) → Equiv A B → Path (Type 0) A B\nt A B e = ext by ua e",
        ),
        // `ua` under Π
        (
            "ua-under-pi",
            "t : (F G : ℕ → Type 0) → ((n : ℕ) → Equiv (F n) (G n)) → F ≡ G\nt F G e = ext by ua e",
        ),
        // `HSet` extensionality: drops `set : IsSet ty` via `hlevel` AND reduces `ty` via `ua`!
        (
            "hset-ext-ua",
            "t : (A B : HSet) → Equiv A.ty B.ty → A ≡ B\nt A B e = ext by ua e",
        ),
        // Chained custom lemmas: `ua` -> `isoToEquiv`
        (
            "ua-iso-chain",
            "t : (A B : Type 0) → Iso A B → Path (Type 0) A B\nt A B i = ext by (ua, isoToEquiv) i",
        ),
        // 2-premise custom extensionality lemma (`HProp-ext`)
        (
            "hprop-ext-two-premises",
            "t : (P Q : HProp) → (P.ty → Q.ty) → (Q.ty → P.ty) → P ≡ Q\nt P Q f g = ext by HProp-ext (f, g)",
        ),
        // Auto-closing `ext by L` with a 0-premise path lemma
        (
            "custom-closing-lemma",
            "t : (a b : ℕ) (p : a ≡ b) → Path (ℕ × Unit {0}) (a, tt) (b, tt)\nt a b p = ext by p",
        ),
    ] {
        let (status, said, _) = check_decl(decl);
        assert_eq!(status, Status::Admitted, "{name}: {said}");
    }
}

#[test]
fn ext_hole_shows_reduced_goal() {
    let src = format!(
        "{PRE}\n\
         t : (R S : Ring) (f g : RingHom R S) → f ≡ g\n\
         t R S f g = ext ?h\n"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.last().expect("t");
        assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
        let goal_text = &d
            .goals
            .first()
            .and_then(|g| g.goal.as_ref())
            .expect("one hole goal")
            .glued;
        assert!(
            goal_text.contains("R.carrier") && goal_text.contains("f.fun"),
            "unexpected hole goal: {goal_text}"
        );
    });
}

#[test]
fn ext_refusals_are_structured() {
    // 1. Goal is no path
    let (status, said, finding) = check_decl("t : ℕ → ℕ\nt n = ext\n");
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(
        matches!(finding, Some(Finding::GoalIsNoPath { .. })),
        "{said}"
    );

    // 2. Already closed, yet trailing term given
    let (status, said, finding) = check_decl("t : (x y : Unit {0}) → x ≡ y\nt x y = ext refl\n");
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(matches!(finding, Some(Finding::AlreadyClosed)), "{said}");

    // 3. Nothing to reduce (base data type ℕ): both with and without trailing term
    let (status, said, finding) = check_decl("t : (a b : ℕ) → a ≡ b → a ≡ b\nt a b p = ext p\n");
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(
        matches!(finding, Some(Finding::NothingToReduce { .. })),
        "{said}"
    );

    let (status, said, finding) = check_decl("t : (a b : ℕ) → a ≡ b\nt a b = ext\n");
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(
        matches!(finding, Some(Finding::NothingToReduce { .. })),
        "{said}"
    );

    // 4. Does not close by reflexivity
    let (status, said, finding) = check_decl("t : (f g : ℕ → ℕ) → f ≡ g\nt f g = ext\n");
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(
        matches!(finding, Some(Finding::DoesNotClose { .. })),
        "{said}"
    );
    assert!(said.contains("ext ?"), "{said}");

    // 5. Type mismatch in trailing term says `ext` reduced (not rewrote) the goal
    let src = format!("{PRE}\nt : (f g : ℕ → ℕ) → f ≡ g\nt f g = ext refl\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.last().expect("t");
        assert_eq!(d.status, Status::Rejected);
        assert!(
            d.notes
                .iter()
                .any(|(_, msg)| msg.contains("`ext` reduced the goal")),
            "notes: {:?}",
            d.notes
        );
    });
}

#[test]
fn ext_notes_idle_entries() {
    // Unused direct entry in `ext by` draws an idle-entry note
    let src = format!(
        "{PRE}\n\
         unused : (x : ℕ) → x ≡ x\n\
         unused x = refl\n\
         t : (f g : ℕ → ℕ) → ((x : ℕ) → f x ≡ g x) → f ≡ g\n\
         t f g h = ext by unused h\n"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.last().expect("t");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(
            d.notes
                .iter()
                .any(|(_, msg)| msg.contains("made no use of") && msg.contains("unused")),
            "expected idle-entry note, got: {:?}",
            d.notes
        );
    });

    // Used custom lemma draws NO idle-entry note
    let src = format!(
        "{PRE}\n\
         t : (P Q : HProp) → (P.ty → Q.ty) → (Q.ty → P.ty) → P ≡ Q\n\
         t P Q f g = ext by HProp-ext (f, g)\n"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.last().expect("t");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(
            !d.notes
                .iter()
                .any(|(_, msg)| msg.contains("made no use of")),
            "unexpected idle-entry note: {:?}",
            d.notes
        );
    });
}

#[test]
fn ext_respects_private_record_fields() {
    let other = "\
pub record Shut : Type 0 where
  it : Unit {0}

pub record Seen : Type 0 where
  pub it : Unit {0}

pub record ShutPair : Type 0 where
  pub tag : Unit {0}
  secret : Unit {0}
";
    let src = format!(
        "from lib.Other use Shut, Seen, ShutPair\n{PRE}\n\
         axiom Box : Type 0 → Type 0\n\
         axiom box_ext : {{A : Type 0}} {{x y : Box A}} → A → x ≡ y\n\n\
         seen_direct : (x y : Seen) → x ≡ y\n\
         seen_direct x y = ext\n\n\
         shut_direct : (x y : Shut) → x ≡ y\n\
         shut_direct x y = ext\n\n\
         shut_pair : (x y : ShutPair) → x ≡ y\n\
         shut_pair x y = ext\n\n\
         seen_via_lemma : (x y : Box Seen) → x ≡ y\n\
         seen_via_lemma x y = ext by box_ext\n\n\
         shut_via_lemma : (x y : Box Shut) → x ≡ y\n\
         shut_via_lemma x y = ext by box_ext\n"
    );
    antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut files = MemoryModules([("lib.Other".into(), other.into())].into_iter().collect());
        let c = check_with(&src, "lib.App", &mut files, CheckOptions::on(stack));
        let decl = |name: &str| c.decls.iter().find(|d| d.name == name).expect(name);
        assert_eq!(
            decl("seen_direct").status,
            Status::Admitted,
            "{:?}",
            decl("seen_direct").errors
        );
        assert_eq!(
            decl("seen_via_lemma").status,
            Status::Admitted,
            "{:?}",
            decl("seen_via_lemma").errors
        );
        assert_eq!(
            decl("shut_direct").status,
            Status::Rejected,
            "shut_direct must not bypass private field"
        );
        assert_eq!(
            decl("shut_pair").status,
            Status::Rejected,
            "shut_pair must not bypass private field"
        );
        assert_eq!(
            decl("shut_via_lemma").status,
            Status::Rejected,
            "shut_via_lemma must not synthesize private record via try_refl/only_element"
        );
    });
}

#[test]
fn ext_custom_lemma_with_dependent_premises() {
    let (status, said, _) = check_decl(
        "\
axiom Dep : (A : Type 0) → (A → Type 0) → Type 0
axiom mk_dep : {A : Type 0} {B : A → Type 0} (a : A) → B a → Dep A B
axiom dep_ext : {A : Type 0} {B : A → Type 0} {a₀ a₁ : A} {b₀ : B a₀} {b₁ : B a₁}
    (p : a₀ ≡ a₁) → PathP (λ i. B (p i)) b₀ b₁ → mk_dep {B = B} a₀ b₀ ≡ mk_dep {B = B} a₁ b₁

t : (A : Type 0) (B : A → Type 0) (a₀ a₁ : A) (b₀ : B a₀) (b₁ : B a₁)
    (p : a₀ ≡ a₁) (q : PathP (λ i. B (p i)) b₀ b₁)
    → mk_dep {B = B} a₀ b₀ ≡ mk_dep {B = B} a₁ b₁
t A B a₀ a₁ b₀ b₁ p q = ext by dep_ext (p, q)
",
    );
    assert_eq!(status, Status::Admitted, "{said}");
}

#[test]
fn ext_cached_hlevel_lemma_not_reported_idle() {
    let src = format!(
        "{PRE}\n\
axiom P : Type 0
axiom P_prop : IsProp P
record TwoP : Type 0 where
  fst : P
  snd : P
t : (a b : TwoP) → a ≡ b
t a b = ext by P_prop
"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        for d in &c.decls {
            assert!(d.errors.is_empty(), "{}: {:?}", d.name, d.errors);
        }
        let d = c.decls.last().expect("t");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(
            !d.notes
                .iter()
                .any(|(_, msg)| msg.contains("made no use of")),
            "unexpected idle-entry note: {:?}",
            d.notes
        );
    });
}

#[test]
fn ext_works_with_open_unrelated_hypothesis_and_level_filter() {
    // 1. An unrelated open hypothesis in scope does not block `ext` from reducing.
    let src = format!(
        "{PRE}\n\
         t : (f g : ℕ → ℕ) → ((x : ℕ) → f x ≡ g x) → f ≡ g\n\
         t f g h = let unused : _ = ?open in ext h\n"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.last().expect("t");
        assert_eq!(d.status, Status::HasHoles, "errors: {:?}", d.errors);
        assert!(d.errors.is_empty(), "errors: {:?}", d.errors);
    });

    // 2. Listing a level lemma on a non-path goal refuses as `GoalIsNoPath` (not `NothingToReduce`).
    let (status, said, finding) = check_decl(
        "\
axiom Le : ℕ → ℕ → Type 0
axiom le_prop : (x y : ℕ) → IsProp (Le x y)
t : ℕ → ℕ
t n = ext by le_prop
",
    );
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(
        matches!(finding, Some(Finding::GoalIsNoPath { .. })),
        "{said}"
    );

    // 3. Aliased and qualified `ext` still print `reduced the goal` on trailing-term mismatch.
    for body in [
        "from Prim use ext as my_ext\n{PRE}\nt : (f g : ℕ → ℕ) → f ≡ g\nt f g = my_ext refl\n",
        "{PRE}\nt : (f g : ℕ → ℕ) → f ≡ g\nt f g = Prim.ext refl\n",
    ] {
        let src = body.replace("{PRE}", PRE);
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.last().expect("t");
            assert_eq!(d.status, Status::Rejected);
            assert!(
                d.notes
                    .iter()
                    .any(|(_, msg)| msg.contains("reduced the goal")),
                "notes: {:?}",
                d.notes
            );
        });
    }
}
