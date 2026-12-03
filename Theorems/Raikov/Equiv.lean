import Mathlib
import Theorems.Raikov.A
import Theorems.Raikov.B

/-!
# Raikov: A ↔ B (Euler)

Both statements are unfolded and matched hypothesis by hypothesis and conclusion by conclusion.
The dictionary is `law_iff`: for measurable `X`, "the law of `X` is `Po(ℝ, r)`" (A) is equivalent
to "`P(X = k) = e^{-r} r^k / k!` for all `k`" (B). The shift is handled by `X - c`.
No copy of Raikov's theorem is used.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TuriMath.Raikov

lemma law_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (r : ℝ≥0) :
    HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) μ ↔ B.PoissonPoints μ X 0 r := by
  have hemb : MeasurableEmbedding (Nat.cast : ℕ → ℝ) := MeasurableEmbedding.natCast
  have hsing : ∀ k : ℕ, ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) {(k : ℝ)}
      = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [hemb.map_apply, ← poissonMeasure_singleton]
    congr 1
    ext n; simp
  have hset : ∀ k : ℕ, {ω | X ω = 0 + (k : ℝ)} = X ⁻¹' {(k : ℝ)} := by
    intro k; ext ω; simp
  constructor
  · intro h k
    rw [hset, ← Measure.map_apply hX (measurableSet_singleton _), h.map_eq, hsing]
  · intro h
    refine ⟨hX.aemeasurable, ?_⟩
    set ν := μ.map X with hν
    have hνsing : ∀ k : ℕ, ν {(k : ℝ)} =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
      intro k
      rw [hν, Measure.map_apply hX (measurableSet_singleton _), ← hset]
      exact h k
    have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
    have hcomap : ν.comap (Nat.cast : ℕ → ℝ) = poissonMeasure r := by
      apply Measure.ext_of_singleton
      intro k
      rw [hemb.comap_apply, Set.image_singleton, hνsing, poissonMeasure_singleton]
    have hrange : ν (Set.range (Nat.cast : ℕ → ℝ)) = 1 := by
      have := hemb.comap_apply ν Set.univ
      rw [hcomap, Set.image_univ] at this
      rw [← this]; simp
    have hnull : ν (Set.range (Nat.cast : ℕ → ℝ))ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hemb.measurableSet_range]; exact hrange
    have : (ν.comap (Nat.cast : ℕ → ℝ)).map (Nat.cast : ℕ → ℝ) = ν.restrict (Set.range _) :=
      hemb.map_comap ν
    rw [hcomap] at this
    rw [this]
    exact (Measure.restrict_eq_self_of_ae_mem (by
      rw [Filter.Eventually, mem_ae_iff]; exact hnull)).symm

lemma shift_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (c : ℝ) (r : ℝ≥0) :
    HasLaw (fun ω => X ω - c) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) μ ↔
      B.PoissonPoints μ X c r := by
  rw [law_iff μ _ (hX.sub_const c)]
  unfold B.PoissonPoints
  refine forall_congr' fun k => ?_
  have : {ω | X ω - c = 0 + (k : ℝ)} = {ω | X ω = c + k} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [this]

lemma exists_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (c : ℝ) :
    (∃ r : ℝ≥0, HasLaw (fun ω => X ω - c) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) μ) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ B.PoissonPoints μ X c lam := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨r, r.2, (shift_iff μ X hX c r).1 h⟩
  · rintro ⟨lam, hl, h⟩
    refine ⟨⟨lam, hl⟩, (shift_iff μ X hX c ⟨lam, hl⟩).2 ?_⟩
    exact h

theorem equiv : A.Statement ↔ B.Statement := by
  have key : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X →
      ((∃ c : ℝ, ∃ r : ℝ≥0,
        HasLaw (fun ω => X ω - c) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) μ) ↔
        ∃ c lam : ℝ, 0 ≤ lam ∧ B.PoissonPoints μ X c lam) := by
    intro Ω _ μ _ X hX
    constructor
    · rintro ⟨c, h⟩
      obtain ⟨lam, h⟩ := (exists_iff μ X hX c).1 h
      exact ⟨c, lam, h⟩
    · rintro ⟨c, lam, h⟩
      exact ⟨c, (exists_iff μ X hX c).2 ⟨lam, h⟩⟩
  have key0 : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X →
      ((∃ r : ℝ≥0, HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) μ) ↔
        ∃ lam : ℝ, 0 ≤ lam ∧ B.PoissonPoints μ X 0 lam) := by
    intro Ω _ μ _ X hX
    simpa using exists_iff μ X hX 0
  constructor
  · intro hA Ω _ μ _ ξ ξ₁ ξ₂ m m₁ m₂ hξ hind hsum
    obtain ⟨h1, h2⟩ := hA Ω μ ξ ξ₁ ξ₂ m m₁ m₂ ((key0 Ω μ ξ m).2 hξ) hsum hind
    exact ⟨(key Ω μ ξ₁ m₁).1 h1, (key Ω μ ξ₂ m₂).1 h2⟩
  · intro hB Ω _ μ _ ξ ξ₁ ξ₂ m m₁ m₂ hξ hsum hind
    obtain ⟨h1, h2⟩ := hB Ω μ ξ ξ₁ ξ₂ m m₁ m₂ ((key0 Ω μ ξ m).1 hξ) hind hsum
    exact ⟨(key Ω μ ξ₁ m₁).2 h1, (key Ω μ ξ₂ m₂).2 h2⟩

end TuriMath.Raikov
