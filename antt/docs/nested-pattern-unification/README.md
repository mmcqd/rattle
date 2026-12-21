# Nested Pattern Unification in AnTT

This directory is a runnable AnTT showcase of **Kovács & Bocquet nested pattern unification** (generalizing AnTT's Miller + single-projection `C1`/`C2` rules to arbitrary nesting of η-records, pairs, dependent Σ-types, 0-field `Unit`, and invertible λ-patterns, while preserving the unifier's soundness law: *each step takes the most general solution or none*).

## Quick start (runnable AnTT)

From `antt/`:

```bash
# Positive showcase: 43 declarations admitted, 0 rejected, 0 holes
# (On upstream `main`: 16 showcase theorems fail with unsolved metavariables + blocked checks)
cargo run -p antt -- check docs/nested-pattern-unification/src/Showcase.antt

# Negative diagnostic showcase: 6 new exact stuck reasons + 3 immediate rigid TypeMismatch rejections
# (On upstream `main`: 0 rejected, 10 unsolved implicits — including a misleading NonLinear error on `f p.0 ≟ p.1`)
cargo run -p antt -- check --no-advice docs/nested-pattern-unification/errors/src/Errors.antt
```

Project layout:
- [`antt-project.json`](antt-project.json) — mounts `std` (`../../lib`)
- [`src/Showcase.antt`](src/Showcase.antt) — 16 runnable theorems + 6 concrete `refl` computation checks covering every new class of solved equations
- [`errors/src/Errors.antt`](errors/src/Errors.antt) — 10 runnable negative examples demonstrating every improved diagnostic

---

## 1. Real-World Library Simplifications (Compared Against Flat Pattern Unification)

We ran a strict differential check across both `lib/` (all 6 subprojects: `lib`, `lib/native`, `lib/native-text`, `lib/reals`, `lib/reals-classical`, `lib/solver` — 262 files, 1,388 RHS `{k = v}` sites and 2,509 `(λ ...)` sites) and `mathlib/`, keeping **only** edits verified to **pass with nested pattern unification** and **fail under flat Miller + single-projection unification**.

- **`lib/` finding:** All 6 `lib/` subprojects had 0 strict diffs because `lib/` was hand-written directly in AnTT using native `elim`/clauses rather than Lean-style `Prod.rec`/`Sigma.cases_on`/`Function.uncurry` indirections.
- **`mathlib/` findings (10 verified explicit-argument drops across 4 distinct record/pattern families):**

| Module & Lines | Declaration | Pattern Class | Explicit Argument(s) Dropped | Upstream `main` Failure |
|---|---|---|---|---|
| `mathlib/src/Topology/Constructions/SumProd.antt:525` | `Continuous.curry` | Record η reassembly (`?f x'.0 x'.1 ≟ g x'`) | `{f = λ a b. g (a, b)}` (and `{g}`) | `unsolved ?0`: `NonLinear` (misleading!) |
| `mathlib/src/GroupTheory/MonoidLocalization/Basic.antt:803,809,835,841` | `Localization.rec_on_subsingleton₂`, `AddLocalization.rec_on_subsingleton₂` | Pair pattern on spine (`?m (Prod.mk x x'')`) | **4** multi-line `{motive = λ x. El (…)}` annotations | `unsolved ?0/?2`: `NonPatternSpine` + `NonLinear` |
| `mathlib/src/ModelTheory/Encoding.antt:596,603,611` | `FirstOrder.Language.BoundedFormula.list_decode-cases` | Dependent Σ-record pattern (`?m (Sigma.mk fst snd)`) | **3** nested `{motive = λ x. motive (… x …)}` annotations | `unsolved ?0`: `NonPatternSpine` + `NonLinear` |
| `mathlib/src/Topology/Sheaves/SheafCondition/PairwiseIntersections.antt:687,727` | `TopCat.Sheaf.inter_union_pullback_cone_lift…` | 1-field wrapper record (`?m (unop ᵒᵖ₀)`) | **2** `{motive = λ x. hom₁ … (obj₂ x) (obj₄ x)}` annotations | `unsolved ?1/?4`: `NonPatternSpine` + `NonLinear` |

### Highlight A — Record η reassembly in `Topology/Constructions/SumProd.antt:525`

```antt
-- BEFORE (upstream `main` fails without `{f = ...}`):
curry {g} x h = uncurry_left {f = λ a b. g (a, b)} x h

-- AFTER (nested pattern unification solves `?f x'.0 x'.1 ≟ g x'` automatically):
curry x h = uncurry_left x h
```

Upstream `main` output when `{f = λ a b. g (a, b)}` is omitted:
```text
mathlib/src/Topology/Constructions/SumProd.antt:525:21: unsolved ?0 in `Continuous.curry`: the implicit argument {f} of `uncurry_left` was not determined
  tried: `?0 ... x'.0 x'.1` ≟ `g x'`: a variable occurs twice among the metavariable's arguments
```

### Highlight B — Nested dependent `Prod.rec` in `GroupTheory/MonoidLocalization/Basic.antt:803–815`

```antt
-- BEFORE (upstream `main` requires 10 lines of motive boilerplate, twice!):
(Prod.rec
    {motive = λ x. El (
      ∀ᵖ λ (b : M × ↥ S). Subsingletonᵖ (
        r (Quotient.mk (OreLocalization.ore_eqv S M) x)
          (Quotient.mk (OreLocalization.ore_eqv S M) b)))}
    (λ x x''. in_all (
      Prod.rec
        {motive = λ x₃. El (Subsingletonᵖ (
            r (Quotient.mk (OreLocalization.ore_eqv S M) (x, x''))
              (Quotient.mk (OreLocalization.ore_eqv S M) x₃)))}
        λ (x₃ : M) (x₄ : ↥ S).
          Subsingleton.enc (r (mk x x'') (mk x₃ x₄)) (h x x₃ x'' x₄)))
    t
  ⬝ b)

-- AFTER (nested pattern unification infers both motives directly from `Prod.mk`):
(Prod.rec
    (λ x x''. in_all (
      Prod.rec
        λ (x₃ : M) (x₄ : ↥ S).
          Subsingleton.enc (r (mk x x'') (mk x₃ x₄)) (h x x₃ x'' x₄)))
    t
  ⬝ b)
```

### Highlight C — Triple nested dependent `Sigma.cases_on` in `ModelTheory/Encoding.antt:596–611`

All three explicit dependent `{motive = λ x. motive (… x …)}` annotations in `FirstOrder.Language.BoundedFormula.list_decode-cases` drop cleanly, because `?motive … (Sigma.mk fst snd)` is now inverted as a dependent Σ-record pattern (while constant motives `λ _. R` were already solved by `main`'s repeated-variable pruning, *dependent* motives could never be pruned and always forced explicit annotations on `main`).

---

## 2. New Classes of Solved Equations (`src/Showcase.antt`)

Every one of the 16 theorems in [`src/Showcase.antt`](src/Showcase.antt) is admitted with zero explicit motive/predicate/function arguments under nested pattern unification and fails on upstream `main`:

1. **Dependent record / Σ / pair / wrapper / Unit eliminators**
   - `nested_prod_rec` (`Prod-rec` nested twice without `{motive = …}`)
   - `nested_sigma_cases` (dependent `Sigma-cases_on` over `Sigma ℕ (Vec A)`)
   - `op_hom_elim` (1-field wrapper record `Op-cases_on` nested twice)
   - `unit_index_elim` (0-field record `tt` inverted directly: `?F tt ≟ T` → `?F := λ _. T`)
2. **Record η reassembly & currying / uncurrying**
   - `curry_left` (`?f p.0 p.1 ≟ g p` → `?f := λ a b. g (a, b)`, mirroring `Continuous.curry`)
   - `use_prod_forall_both_ways` (both `?P p.0 p.1 ≟ Q p` and `?P (a, b) ≟ R a b` at concrete points)
   - `triple_reassemble` (3-field record `Triple` reassembled from permuted projections `?P u.third u.first u.second ≟ Q u`)
3. **Higher-order λ-patterns**
   - `higher_order_flip_rel` (argument-swapping λ-pattern `?P (λ a b. r b a) ≟ Q r`)
   - `prod_fun_universal` (merging projected components of a function-valued record: `?P (λ x. (k x).0) (λ x. (k x).1) ≟ Q k`)
   - `higher_order_uncurry` (`?P (λ p. k p.0 p.1) ≟ Q k`)
   - `higher_order_curry` (`?P (λ a b. k (a, b)) ≟ Q k`)
   - `third_order_solve` (3rd-order nested λ + pair: `?P (λ h. j (λ a b. h (a, b))) ≟ Q j`)
4. **Unfolding, pruning behind nested patterns, and mixed `App`/`Proj` spines**
   - `unfold_behind_proj` (`?f p.0 ≟ suc (fst_nat p)`, unfolding `fst_nat`)
   - `computes_away_other_field` (`?f p.0 ≟ const_k (suc p.0) p.1`, unfolding `const_k`)
   - `prune_under_pair` (`?f (x, y) ≟ ?g x y z`, pruning `z` from `?g`)
   - `mixed_app_proj_spine` (`(?f (x, y)).0 z ≟ x + z` and `(?f (x, y)).1 ≟ y`, splitting the result and inverting the pair in each field)
5. **Concrete `refl` computation checks (`check_*`)** verifying the inferred solutions compute to the exact canonical terms.

---

## 3. Improved Error Messages (`errors/src/Errors.antt`)

Running `antt check --no-advice docs/nested-pattern-unification/errors/src/Errors.antt` shows three concrete diagnostic improvements over upstream `main`:

1. **Fixes a misleading diagnostic on partial records:** on `?0 p.0 ≟ p.1`, `main` blamed `NonLinear` (*"a variable occurs twice among the metavariable's arguments"* — even though `p.0` only appears once!). We now report `PartialRecord`: *"the other side needs a field or whole record that the metavariable only receives partially"*.
2. **Replaces generic `NonPatternSpine` with 5 precise λ-pattern diagnostics:** distinguishes unused binders, partial binder projections, nested non-linearity, captured outer variables, and bound-variable heads inside λ-arguments.
3. **Promotes 3 stuck holes to immediate rigid `TypeMismatch` rejections:** scope violations and occurs-check failures behind nested pair or λ-projection patterns now fail immediately with the exact offending variable name (`z`, `b`) or *"would have to contain itself"*, instead of leaving an unsolved metavariable.

### Captured `antt check` Before vs. After (`errors/src/Errors.antt`)

| Case | Equation | Flat Pattern Unification | Nested Pattern Unification |
|---|---|---|---|
| `err_partial_record` | `?0 p.0 ≟ p.1` | `unsolved ?0`: **a variable occurs twice among the metavariable's arguments** *(wrong!)* | `unsolved ?0` (`PartialRecord`): **the other side needs a field or whole record that the metavariable only receives partially** |
| `err_partial_lam_record` | `?0 (λ x. (g x).0) a ≟ (g a).1` | `unsolved ?0`: *applied to something other than distinct variables* | `unsolved ?0` (`PartialRecord`): **the other side needs a field or whole record that the metavariable only receives partially** |
| `err_unused_binder` | `?0 (λ x. c) ≟ c` | `unsolved ?0`: *applied to something other than distinct variables* | `unsolved ?0` (`UnusedPatternBinder`): **a λ-argument of the metavariable does not use one of its binders** |
| `err_partial_binder` | `?1 (λ p. (g p.0, h p.1)) ≟ (g zero, h zero)` | `unsolved ?1`: *applied to something other than distinct variables* | `unsolved ?1` (`PartialPatternBinder`): **a λ-argument of the metavariable only passes part of one of its binders to the head** |
| `err_nested_nonlinear` | `?0 (λ x. g x x) a ≟ g a a` | `unsolved ?0`: *applied to something other than distinct variables* | `unsolved ?0` (`NestedNonLinear`): **a binder occurs twice inside a λ-argument of the metavariable** |
| `err_captured_outer` | `?0 (λ x. g x a) b ≟ g b a` | `unsolved ?0`: *applied to something other than distinct variables* | `unsolved ?0` (`CapturedInPattern`): **an argument inside a λ-argument of the metavariable names a variable bound outside that λ** |
| `err_bound_head` | `?0 (λ x. x) ≟ 0` | `unsolved ?0`: *applied to something other than distinct variables* | `unsolved ?0` (`BoundHeadInPattern`): **a λ-argument of the metavariable returns or applies its own binder rather than an outer variable** |
| `err_scope_in_pair` | `?0 (x, y) ≟ z` | `unsolved ?0`: *applied to something other than distinct variables* | **`TypeMismatch` (rigid):** `_ (?0) must be one term over the variables in scope there, and \`z\` is not among them` |
| `err_scope_in_partial_lam` | `?0 (λ x. (g x).0) a ≟ (g b).0` | `unsolved ?0`: *applied to something other than distinct variables* | **`TypeMismatch` (rigid):** `_ (?0) must be one term over the variables in scope there, and \`b\` is not among them` |
| `err_occurs_in_pair` | `?0 (x, y) ≟ suc (?0 (x, y))` | `unsolved ?0`: *applied to something other than distinct variables* | **`TypeMismatch` (rigid):** `_ (?0) would have to contain itself` |
