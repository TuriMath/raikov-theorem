import Mathlib

/-!
# Raikov's theorem: statement A (Noether)

Source (issue TuriMath/raikov-theorem#1, Wikipedia "Raikov's theorem"; Raikov 1937):
> Suppose that a random variable ξ has a Poisson distribution and admits a decomposition as a sum
> ξ = ξ₁ + ξ₂ of two independent random variables. Then the distribution of each summand is a
> shifted Poisson distribution.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TuriMath.Raikov.A

/-- Raikov's theorem.

Mapping from the source quote to the Lean, one line each:
* "random variable(s)" → `ξ ξ₁ ξ₂ : Ω → ℝ`, real-valued and `Measurable`, all on one probability
  space `(Ω, P)` with `IsProbabilityMeasure P`. `Ω : Type` (universe 0).
* "ξ has a Poisson distribution" → `∃ r : ℝ≥0, HasLaw ξ Po(ℝ, r) P`: the law of `ξ` is the
  Poisson law of some rate `r ≥ 0` on `{0,1,2,…}`, pushed into `ℝ` by `Nat.cast`
  (Mathlib's `poissonMeasure`). Rate `0` (point mass at `0`) is allowed.
* "ξ = ξ₁ + ξ₂" → `ξ =ᵐ[P] ξ₁ + ξ₂` (almost surely; the usual reading for random variables).
* "two independent random variables" → `IndepFun ξ₁ ξ₂ P`.
* "the distribution of each summand is a shifted Poisson distribution" → for each `i`,
  `∃ c : ℝ, ∃ r : ℝ≥0, HasLaw (fun ω => ξᵢ ω - c) Po(ℝ, r) P`, i.e. `ξᵢ - c` is Poisson.
  The shift `c` is any real (the quote does not say integer); rate `0` is allowed.
  No relation between the rates or the shifts is claimed: the quote states none. -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ ξ₁ ξ₂ : Ω → ℝ),
    Measurable ξ → Measurable ξ₁ → Measurable ξ₂ →
    (∃ r : ℝ≥0, HasLaw ξ ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P) →
    ξ =ᵐ[P] ξ₁ + ξ₂ →
    IndepFun ξ₁ ξ₂ P →
    (∃ c : ℝ, ∃ r : ℝ≥0,
        HasLaw (fun ω => ξ₁ ω - c) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P) ∧
    (∃ c : ℝ, ∃ r : ℝ≥0,
        HasLaw (fun ω => ξ₂ ω - c) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P)

/-! ## Sanity section

All hypotheses of `Statement` hold at once: `Ω = ℕ`, `P = Poisson(1)`, `ξ = ξ₁ = Nat.cast`,
`ξ₂ = 0` (a constant is independent of anything). -/

example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ ξ₁ ξ₂ : Ω → ℝ),
      Measurable ξ ∧ Measurable ξ₁ ∧ Measurable ξ₂ ∧
      (∃ r : ℝ≥0, HasLaw ξ ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P) ∧
      ξ =ᵐ[P] ξ₁ + ξ₂ ∧
      IndepFun ξ₁ ξ₂ P := by
  refine ⟨ℕ, inferInstance, poissonMeasure 1, inferInstance, (Nat.cast : ℕ → ℝ),
    (Nat.cast : ℕ → ℝ), fun _ => (0 : ℝ), measurable_from_nat, measurable_from_nat,
    measurable_const, ⟨1, ⟨measurable_from_nat.aemeasurable, rfl⟩⟩, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun n => by simp)
  · exact indepFun_const_right _ _

/-- A nontrivial instance: `ξ₁, ξ₂` two independent Poisson(1) coordinates on `ℕ × ℕ`,
`ξ = ξ₁ + ξ₂` is Poisson(2). Shows the hypotheses are met with both summands non-constant. -/
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ ξ₁ ξ₂ : Ω → ℝ),
      Measurable ξ ∧ Measurable ξ₁ ∧ Measurable ξ₂ ∧
      (∃ r : ℝ≥0, HasLaw ξ ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P) ∧
      ξ =ᵐ[P] ξ₁ + ξ₂ ∧
      IndepFun ξ₁ ξ₂ P := by
  have hind : IndepFun (fun p : ℕ × ℕ => (p.1 : ℝ)) (fun p : ℕ × ℕ => (p.2 : ℝ))
      ((poissonMeasure 1).prod (poissonMeasure 1)) :=
    have h0 : IndepFun (Prod.fst : ℕ × ℕ → ℕ) Prod.snd
        ((poissonMeasure 1).prod (poissonMeasure 1)) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod]
      simp
    h0.comp measurable_from_nat measurable_from_nat
  have h1 : HasLaw (fun p : ℕ × ℕ => (p.1 : ℝ)) ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ))
      ((poissonMeasure 1).prod (poissonMeasure 1)) :=
    ⟨by fun_prop, by
      rw [show (fun p : ℕ × ℕ => (p.1 : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_from_nat measurable_fst, Measure.map_fst_prod]
      simp⟩
  have h2 : HasLaw (fun p : ℕ × ℕ => (p.2 : ℝ)) ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ))
      ((poissonMeasure 1).prod (poissonMeasure 1)) :=
    ⟨by fun_prop, by
      rw [show (fun p : ℕ × ℕ => (p.2 : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_from_nat measurable_snd, Measure.map_snd_prod]
      simp⟩
  refine ⟨ℕ × ℕ, inferInstance, (poissonMeasure 1).prod (poissonMeasure 1), inferInstance,
    fun p => (p.1 : ℝ) + (p.2 : ℝ), fun p => (p.1 : ℝ), fun p => (p.2 : ℝ),
    by fun_prop, by fun_prop, by fun_prop, ⟨1 + 1, ?_⟩, Filter.Eventually.of_forall (fun _ => rfl),
    hind⟩
  exact hind.hasLaw_add_map_cast_poissonMeasure h1 h2

end TuriMath.Raikov.A
