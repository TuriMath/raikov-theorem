import Mathlib

/-!
# Raikov's theorem: statement B (Gauss, blind formalizer B)

Source (issue TuriMath/raikov-theorem#1, quoted exactly):
> Suppose that a random variable $\xi$ has a Poisson distribution and admits a decomposition as a
> sum $\xi = \xi_1 + \xi_2$ of two independent random variables. Then the distribution of each
> summand is a shifted Poisson distribution.

Phrasing choice: elementary point masses. "`X` has a Poisson law with parameter `λ ≥ 0`" is written
`∀ k : ℕ, P(X = k) = e^{-λ} λ^k / k!`. Since these numbers sum to `1`, this already forces `X ∈ ℕ`
almost surely, so it pins down the whole law (it is the law `Po(ℝ, λ)` of Mathlib).
"Shifted Poisson with shift `c`" is `∀ k : ℕ, P(X = c + k) = e^{-λ} λ^k / k!`.
For `λ = 0` the formula reads `P(X = c) = 1` (as `0 ^ 0 = 1`), the point mass, which is allowed.

Mapping, one line per part of the quote:
* "a random variable ξ", "ξ₁", "ξ₂"   ↦ `ξ ξ₁ ξ₂ : Ω → ℝ`, `Measurable`, on one probability space `(Ω, μ)`.
* "ξ has a Poisson distribution"       ↦ `∃ lam, 0 ≤ lam ∧ PoissonPoints μ ξ 0 lam` (shift `0`).
* "ξ = ξ₁ + ξ₂"                        ↦ `ξ =ᵐ[μ] ξ₁ + ξ₂` (almost surely, the usual reading).
* "two independent random variables"   ↦ `IndepFun ξ₁ ξ₂ μ`.
* "each summand is shifted Poisson"    ↦ for `i = 1, 2`: `∃ c lam, 0 ≤ lam ∧ PoissonPoints μ ξᵢ c lam`,
                                          `c : ℝ` any real (not forced to be an integer), `lam ≥ 0`.
Not added (the quote does not say them): `λ₁ + λ₂ = λ`, `c₁ + c₂ = 0`.
-/

namespace TuriMath.Raikov.B

open MeasureTheory ProbabilityTheory

/-- `X` puts mass `e^{-λ} λ^k / k!` on the point `c + k`, for every `k = 0, 1, 2, …`
(a Poisson law with parameter `lam`, shifted by `c`). -/
def PoissonPoints {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (c lam : ℝ) : Prop :=
  ∀ k : ℕ, μ {ω | X ω = c + k} = ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ))

/-- Raikov's theorem (1937), statement B. -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ ξ₁ ξ₂ : Ω → ℝ),
    Measurable ξ → Measurable ξ₁ → Measurable ξ₂ →
    (∃ lam : ℝ, 0 ≤ lam ∧ PoissonPoints μ ξ 0 lam) →
    IndepFun ξ₁ ξ₂ μ →
    ξ =ᵐ[μ] ξ₁ + ξ₂ →
    (∃ c₁ lam₁ : ℝ, 0 ≤ lam₁ ∧ PoissonPoints μ ξ₁ c₁ lam₁) ∧
    (∃ c₂ lam₂ : ℝ, 0 ≤ lam₂ ∧ PoissonPoints μ ξ₂ c₂ lam₂)

/-! ## Sanity section -/

section Sanity

open scoped NNReal

/-- On `Ω = ℕ` with the Poisson law `Po(r)`, the identity `ω ↦ (ω : ℝ)` has point masses
`e^{-r} r^k / k!` at `k`. -/
lemma poissonPoints_cast (r : ℝ≥0) :
    PoissonPoints (poissonMeasure r) (fun ω : ℕ => (ω : ℝ)) 0 r := by
  intro k
  have hset : {ω : ℕ | (ω : ℝ) = 0 + k} = {k} := by
    ext ω; simp
  rw [hset, poissonMeasure_singleton]

/-- The hypotheses can all hold at once, with a genuinely random `ξ`:
`Ω = ℕ`, `μ = Po(1)`, `ξ = ξ₁ = (ω : ℝ)`, `ξ₂ = 0`. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (ξ ξ₁ ξ₂ : Ω → ℝ),
    Measurable ξ ∧ Measurable ξ₁ ∧ Measurable ξ₂ ∧
    (∃ lam : ℝ, 0 ≤ lam ∧ PoissonPoints μ ξ 0 lam) ∧
    IndepFun ξ₁ ξ₂ μ ∧ ξ =ᵐ[μ] ξ₁ + ξ₂ := by
  refine ⟨ℕ, inferInstance, poissonMeasure 1, inferInstance,
    fun ω => (ω : ℝ), fun ω => (ω : ℝ), fun _ => 0,
    measurable_from_nat, measurable_from_nat, measurable_const,
    ⟨1, zero_le_one, by simpa using poissonPoints_cast 1⟩,
    indepFun_const_right _ _, ?_⟩
  exact Filter.Eventually.of_forall (fun ω => by simp)

/-- Concrete case 1: a constant `X ≡ 5` is "Poisson with parameter 0 shifted by 5":
`P(X = 5) = 1 = e^0 · 0^0 / 0!`, and `P(X = 5 + k) = 0 = e^0 · 0^k / k!` for `k ≥ 1`. -/
example : PoissonPoints (Measure.dirac ()) (fun _ : Unit => (5 : ℝ)) 5 0 := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have : {ω : Unit | (5 : ℝ) = 5 + k} = ∅ := by
      ext ω; simp [hk']
    rw [this]
    simp [zero_pow hk.ne']

/-- Concrete case 2: under `Po(2)`, `P(ξ = 0) = e^{-2}` and `P(ξ = 1) = 2 e^{-2}`. -/
example : (poissonMeasure 2) {ω : ℕ | (ω : ℝ) = 0 + (1 : ℕ)}
    = ENNReal.ofReal (2 * Real.exp (-2)) := by
  rw [poissonPoints_cast 2 1]
  congr 1; push_cast; ring

/-- Concrete case 3: the conclusion's shape is met by the example above, with
`c₁ = 0, λ₁ = 1` for `ξ₁ = (ω : ℝ)` and `c₂ = 0, λ₂ = 0` for `ξ₂ = 0` (a point mass). -/
example :
    (∃ c₁ lam₁ : ℝ, 0 ≤ lam₁ ∧ PoissonPoints (poissonMeasure 1) (fun ω : ℕ => (ω : ℝ)) c₁ lam₁) ∧
    (∃ c₂ lam₂ : ℝ, 0 ≤ lam₂ ∧ PoissonPoints (poissonMeasure 1) (fun _ : ℕ => (0 : ℝ)) c₂ lam₂) := by
  refine ⟨⟨0, 1, zero_le_one, by simpa using poissonPoints_cast 1⟩, ⟨0, 0, le_rfl, ?_⟩⟩
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have : {ω : ℕ | (0 : ℝ) = 0 + k} = ∅ := by
      ext ω; simp only [zero_add, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hk' h.symm
    rw [this]
    simp [zero_pow hk.ne']

end Sanity

end TuriMath.Raikov.B
