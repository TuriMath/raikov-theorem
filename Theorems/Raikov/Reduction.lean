import Mathlib
import Theorems.Raikov.Analysis

/-!
# Raikov: reduction to ℕ-valued variables (Euler)

Pure-ℕ lemma `reduce`: independent ℕ-valued `K₁, K₂` with `K₁ + K₂ = J + t` a.s. and `J` Poisson
have `K₁ = a₁ + (Poisson β)` for some `a₁`. The summands are shifted to start at their minimal
atoms, which makes `Data` (Analysis.lean) applicable.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Nat

namespace TuriMath.Raikov

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measure_congr_pred {p q : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω ↔ q ω) :
    μ {ω | p ω} = μ {ω | q ω} :=
  measure_congr (Filter.eventuallyEqSet_iff.2 (h.mono fun ω hω => by simpa using hω))

lemma sum_atoms [IsProbabilityMeasure μ] (K : Ω → ℕ) (hK : Measurable K) :
    ∑' k, μ {ω | K ω = k} = 1 := by
  have hset : ∀ k, MeasurableSet {ω | K ω = k} := fun k => hK (measurableSet_singleton k)
  rw [← measure_iUnion (f := fun k => {ω | K ω = k}) ?_ hset]
  · have : (⋃ k, {ω | K ω = k}) = Set.univ := by ext ω; simp
    rw [this]; exact measure_univ
  · intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => hij ?_
    exact (show K ω = i from hi).symm.trans hj

lemma conv_apply (K₁ K₂ : Ω → ℕ) (h₁ : Measurable K₁) (h₂ : Measurable K₂)
    (hind : IndepFun K₁ K₂ μ) (n : ℕ) :
    μ {ω | K₁ ω + K₂ ω = n} =
      ∑ ij ∈ antidiagonal n, μ {ω | K₁ ω = ij.1} * μ {ω | K₂ ω = ij.2} := by
  have hset : {ω | K₁ ω + K₂ ω = n} =
      ⋃ ij ∈ antidiagonal n, ({ω | K₁ ω = ij.1} ∩ {ω | K₂ ω = ij.2}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, Prod.exists,
      HasAntidiagonal.mem_antidiagonal]
    constructor
    · intro h; exact ⟨K₁ ω, K₂ ω, h, rfl, rfl⟩
    · rintro ⟨i, j, hij, rfl, rfl⟩; exact hij
  rw [hset, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    exact hind.measure_inter_preimage_eq_mul {ij.1} {ij.2} (measurableSet_singleton _)
      (measurableSet_singleton _)
  · intro ij hij ij' hij' hne
    refine Set.disjoint_left.2 fun ω hω hω' => hne ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω hω'
    exact Prod.ext (hω.1.symm.trans hω'.1) (hω.2.symm.trans hω'.2)
  · intro ij _
    exact (h₁ (measurableSet_singleton _)).inter (h₂ (measurableSet_singleton _))

lemma exists_of_pos_ae (S : Set Ω) (hS : μ S ≠ 0) {p : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω) :
    ∃ ω ∈ S, p ω := by
  by_contra hcon
  push_neg at hcon
  apply hS
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
  exact hcon ω hω

lemma ae_le_of_atoms_zero (K : Ω → ℕ) (a : ℕ) (h : ∀ i < a, μ {ω | K ω = i} = 0) :
    ∀ᵐ ω ∂μ, a ≤ K ω := by
  have : ∀ᵐ ω ∂μ, ∀ i : ℕ, i < a → K ω ≠ i := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i < a
    · have := h i hi
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' hi
  filter_upwards [this] with ω hω
  by_contra hlt
  exact hω (K ω) (not_le.1 hlt) rfl

lemma reduce [IsProbabilityMeasure μ] (K₁ K₂ J : Ω → ℕ) (h₁ : Measurable K₁) (h₂ : Measurable K₂)
    (hJ : Measurable J) (hind : IndepFun K₁ K₂ μ) (t : ℕ)
    (hsum : ∀ᵐ ω ∂μ, K₁ ω + K₂ ω = J ω + t) (lam : ℝ) (hlam : 0 ≤ lam)
    (hJp : ∀ k, μ {ω | J ω = k} = ENNReal.ofReal (Real.exp (-lam) * lam ^ k / k !)) :
    ∃ a₁ : ℕ, ∃ β : ℝ, 0 ≤ β ∧
      ∀ k, μ {ω | K₁ ω = a₁ + k} = ENNReal.ofReal (Real.exp (-β) * β ^ k / k !) := by
  classical
  -- first atoms
  have hex : ∀ (K : Ω → ℕ), Measurable K → ∃ i, μ {ω | K ω = i} ≠ 0 := by
    intro K hK
    by_contra hcon
    push_neg at hcon
    have := sum_atoms (μ := μ) K hK
    simp only [hcon, tsum_zero] at this
    exact zero_ne_one this
  obtain ⟨e₁, he₁⟩ := hex K₁ h₁
  obtain ⟨e₂, he₂⟩ := hex K₂ h₂
  set a₁ := Nat.find (⟨e₁, he₁⟩ : ∃ i, μ {ω | K₁ ω = i} ≠ 0) with ha₁
  set a₂ := Nat.find (⟨e₂, he₂⟩ : ∃ i, μ {ω | K₂ ω = i} ≠ 0) with ha₂
  have hA : μ {ω | K₁ ω = a₁} ≠ 0 := Nat.find_spec (⟨e₁, he₁⟩ : ∃ i, μ {ω | K₁ ω = i} ≠ 0)
  have hB : μ {ω | K₂ ω = a₂} ≠ 0 := Nat.find_spec (⟨e₂, he₂⟩ : ∃ i, μ {ω | K₂ ω = i} ≠ 0)
  have hA' : ∀ i < a₁, μ {ω | K₁ ω = i} = 0 := fun i hi => by
    have := Nat.find_min (⟨e₁, he₁⟩ : ∃ i, μ {ω | K₁ ω = i} ≠ 0) hi
    simpa using this
  have hB' : ∀ i < a₂, μ {ω | K₂ ω = i} = 0 := fun i hi => by
    have := Nat.find_min (⟨e₂, he₂⟩ : ∃ i, μ {ω | K₂ ω = i} ≠ 0) hi
    simpa using this
  have hge₁ := ae_le_of_atoms_zero K₁ a₁ hA'
  have hge₂ := ae_le_of_atoms_zero K₂ a₂ hB'
  -- t = a₁ + a₂
  have hle : t ≤ a₁ + a₂ := by
    have hpos : μ ({ω | K₁ ω = a₁} ∩ {ω | K₂ ω = a₂}) ≠ 0 := by
      have := hind.measure_inter_preimage_eq_mul {a₁} {a₂} (measurableSet_singleton _)
        (measurableSet_singleton _)
      change μ (K₁ ⁻¹' {a₁} ∩ K₂ ⁻¹' {a₂}) ≠ 0
      rw [this]
      exact mul_ne_zero hA hB
    obtain ⟨ω, ⟨hω1, hω2⟩, hω⟩ := exists_of_pos_ae _ hpos hsum
    have e1 : K₁ ω = a₁ := hω1
    have e2 : K₂ ω = a₂ := hω2
    omega
  have hge : a₁ + a₂ ≤ t := by
    have hpos : μ {ω | J ω = 0} ≠ 0 := by
      rw [hJp 0]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, ne_eq,
        ENNReal.ofReal_eq_zero, not_le]
      exact Real.exp_pos _
    obtain ⟨ω, hω1, hω⟩ := exists_of_pos_ae _ hpos (hsum.and (hge₁.and hge₂))
    have e1 : J ω = 0 := hω1
    obtain ⟨hs, hg1, hg2⟩ := hω
    omega
  have ht : t = a₁ + a₂ := le_antisymm hle hge
  -- shifted variables
  set K₁' : Ω → ℕ := fun ω => K₁ ω - a₁ with hK₁'
  set K₂' : Ω → ℕ := fun ω => K₂ ω - a₂ with hK₂'
  have m₁' : Measurable K₁' := (measurable_from_nat (f := fun n : ℕ => n - a₁)).comp h₁
  have m₂' : Measurable K₂' := (measurable_from_nat (f := fun n : ℕ => n - a₂)).comp h₂
  have hind' : IndepFun K₁' K₂' μ :=
    hind.comp (measurable_from_nat (f := fun n : ℕ => n - a₁))
      (measurable_from_nat (f := fun n : ℕ => n - a₂))
  have hsum' : ∀ᵐ ω ∂μ, K₁' ω + K₂' ω = J ω := by
    filter_upwards [hsum, hge₁, hge₂] with ω hs h1 h2
    simp only [hK₁', hK₂']
    omega
  have hconv := conv_apply K₁' K₂' m₁' m₂' hind'
  set P : ℕ → ℝ≥0∞ := fun k => μ {ω | K₁' ω = k} with hP
  set Q : ℕ → ℝ≥0∞ := fun k => μ {ω | K₂' ω = k} with hQ
  have hconv' : ∀ n, ∑ ij ∈ antidiagonal n, P ij.1 * Q ij.2 =
      ENNReal.ofReal (Real.exp (-lam) * lam ^ n / n !) := by
    intro n
    rw [← hconv n, ← hJp n]
    exact (measure_congr_pred (hsum'.mono fun ω hω => by rw [hω])).symm
  have hP0 : P 0 ≠ 0 := by
    have : P 0 = μ {ω | K₁ ω = a₁} := by
      refine measure_congr_pred (hge₁.mono fun ω hω => ?_)
      simp only [hK₁']; omega
    rw [this]; exact hA
  have hQ0 : Q 0 ≠ 0 := by
    have : Q 0 = μ {ω | K₂ ω = a₂} := by
      refine measure_congr_pred (hge₂.mono fun ω hω => ?_)
      simp only [hK₂']; omega
    rw [this]; exact hB
  have hPfin : ∀ k, P k ≠ ∞ := fun k => measure_ne_top _ _
  have hQfin : ∀ k, Q k ≠ ∞ := fun k => measure_ne_top _ _
  have hPsum : ∑' k, P k = 1 := sum_atoms K₁' m₁'
  set p : ℕ → ℝ := fun k => (P k).toReal with hp
  set q : ℕ → ℝ := fun k => (Q k).toReal with hq
  have hD : Data lam p q :=
    { hlam := hlam
      hp := fun k => ENNReal.toReal_nonneg
      hq := fun k => ENNReal.toReal_nonneg
      hp0 := ENNReal.toReal_pos hP0 (hPfin 0)
      hq0 := ENNReal.toReal_pos hQ0 (hQfin 0)
      hconv := fun n => by
        have := congrArg ENNReal.toReal (hconv' n)
        rw [ENNReal.toReal_sum (fun ij _ => ENNReal.mul_ne_top (hPfin _) (hQfin _)),
          ENNReal.toReal_ofReal (by positivity)] at this
        simpa [hp, hq, ENNReal.toReal_mul] using this }
  have hpsum : HasSum p 1 := by
    have hs : Summable p := ENNReal.summable_toReal (by rw [hPsum]; exact ENNReal.one_ne_top)
    have := ENNReal.tsum_toReal_eq hPfin
    rw [hPsum] at this
    simpa [hp] using (hs.hasSum_iff).2 (by simpa using this.symm)
  obtain ⟨β, hβ, hform⟩ := hD.form
  have hp0 : p 0 = Real.exp (-β) := by
    have h1 : HasSum (fun k => p 0 * (β ^ k / k !)) (p 0 * Real.exp β) := by
      refine HasSum.mul_left _ ?_
      have := NormedSpace.expSeries_div_hasSum_exp β
      rwa [← Real.exp_eq_exp_ℝ] at this
    have h2 : HasSum p (p 0 * Real.exp β) := by
      convert h1 using 1
      funext k; rw [hform k]; ring
    have := h2.unique hpsum
    have h3 : p 0 = (Real.exp β)⁻¹ := by
      field_simp; linarith
    rw [h3, Real.exp_neg]
  refine ⟨a₁, β, hβ, fun k => ?_⟩
  have hk : μ {ω | K₁ ω = a₁ + k} = P k := by
    refine measure_congr_pred (hge₁.mono fun ω hω => ?_)
    simp only [hK₁']; omega
  rw [hk]
  have : P k = ENNReal.ofReal (p k) := (ENNReal.ofReal_toReal (hPfin k)).symm
  rw [this, hform k, hp0]

end TuriMath.Raikov
