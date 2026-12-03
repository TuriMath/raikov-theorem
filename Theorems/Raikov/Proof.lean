import Mathlib
import Theorems.Raikov.A
import Theorems.Raikov.B
import Theorems.Raikov.Equiv
import Theorems.Raikov.Analysis
import Theorems.Raikov.Reduction

/-!
# Raikov's theorem: proof (Euler)

`half` handles one summand: `exists_shift` shows `ξ₂ + x₀` is a.s. ℕ-valued for some `x₀` (Fubini
on the product law), then `reduce` and the analytic core finish. `mainB` is the point-mass
statement and `main : A.Statement` follows from the locked equivalence.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal

namespace TuriMath.Raikov

variable {Ω : Type} [MeasurableSpace Ω]

/-- If `ξ₁ + ξ₂` is a.s. a natural number and `ξ₁, ξ₂` are independent, then `ξ₂` is a.s. a
natural number minus a constant. -/
lemma exists_shift (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ₁ ξ₂ ξ : Ω → ℝ)
    (m₁ : Measurable ξ₁) (m₂ : Measurable ξ₂) (_m : Measurable ξ)
    (hind : IndepFun ξ₁ ξ₂ μ) (hsum : ξ =ᵐ[μ] ξ₁ + ξ₂)
    (hN : ∀ᵐ ω ∂μ, ∃ n : ℕ, ξ ω = n) :
    ∃ x₀ : ℝ, ∀ᵐ ω ∂μ, ∃ n : ℕ, x₀ + ξ₂ ω = n := by
  set S : Set (ℝ × ℝ) := {z | ∃ n : ℕ, z.1 + z.2 = n} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋃ n : ℕ, {z : ℝ × ℝ | z.1 + z.2 = n} := by
      ext z; simp [hS]
    rw [this]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have hmap : μ.map (fun ω => (ξ₁ ω, ξ₂ ω)) = (μ.map ξ₁).prod (μ.map ξ₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map m₁.aemeasurable m₂.aemeasurable).1 hind
  have hae : ∀ᵐ z ∂(μ.map ξ₁).prod (μ.map ξ₂), z ∈ S := by
    rw [← hmap]
    refine (ae_map_iff (p := fun z => z ∈ S) (m₁.prodMk m₂).aemeasurable hSm).2 ?_
    filter_upwards [hsum, hN] with ω h1 h2
    obtain ⟨n, hn⟩ := h2
    refine ⟨n, ?_⟩
    have : ξ ω = ξ₁ ω + ξ₂ ω := h1
    show ξ₁ ω + ξ₂ ω = n
    rw [← this]; exact hn
  have h1 := Measure.ae_ae_of_ae_prod hae
  obtain ⟨x₁, hx₁⟩ := h1.exists
  refine ⟨x₁, ?_⟩
  exact ae_of_ae_map m₂.aemeasurable hx₁

lemma poisson_hasSum (lam : ℝ) (hlam : 0 ≤ lam) :
    HasSum (fun n : ℕ => Real.exp (-lam) * lam ^ n / n !) 1 :=
  hasSum_one_poissonMeasure ⟨lam, hlam⟩

lemma ae_nat_of_poisson (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ) (m : Measurable ξ)
    (lam : ℝ) (hlam : 0 ≤ lam) (hξ : B.PoissonPoints μ ξ 0 lam) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, ξ ω = n := by
  have hset : ∀ k : ℕ, MeasurableSet {ω | ξ ω = k} := fun k =>
    measurableSet_eq_fun m measurable_const
  have hU : μ (⋃ k : ℕ, {ω | ξ ω = k}) = 1 := by
    rw [measure_iUnion ?_ hset]
    · have h1 : ∀ k : ℕ, μ {ω | ξ ω = k} =
          ENNReal.ofReal (Real.exp (-lam) * lam ^ k / k !) := by
        intro k
        have := hξ k
        simpa using this
      simp_rw [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (poisson_hasSum lam hlam).summable,
        (poisson_hasSum lam hlam).tsum_eq]
      simp
    · intro i j hij
      refine Set.disjoint_left.2 fun ω hi hj => hij ?_
      have : (i : ℝ) = j := hi.symm.trans hj
      exact_mod_cast this
  have : μ (⋃ k : ℕ, {ω | ξ ω = k})ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion hset)]; exact hU
  rw [Filter.Eventually, mem_ae_iff]
  convert this using 2
  ext ω; simp

theorem half (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ ξ₁ ξ₂ : Ω → ℝ) (m : Measurable ξ) (m₁ : Measurable ξ₁) (m₂ : Measurable ξ₂)
    (lam : ℝ) (hlam : 0 ≤ lam) (hξ : B.PoissonPoints μ ξ 0 lam)
    (hind : IndepFun ξ₁ ξ₂ μ) (hsum : ξ =ᵐ[μ] ξ₁ + ξ₂) :
    ∃ c lam₁ : ℝ, 0 ≤ lam₁ ∧ B.PoissonPoints μ ξ₁ c lam₁ := by
  have hN := ae_nat_of_poisson μ ξ m lam hlam hξ
  obtain ⟨x₀, hx₀⟩ := exists_shift μ ξ₁ ξ₂ ξ m₁ m₂ m hind hsum hN
  obtain ⟨y₀, hy₀⟩ := exists_shift μ ξ₂ ξ₁ ξ m₂ m₁ m hind.symm
    (hsum.trans (Filter.Eventually.of_forall fun ω => by simp [add_comm])) hN
  set K₁ : Ω → ℕ := fun ω => ⌊y₀ + ξ₁ ω⌋₊ with hK₁
  set K₂ : Ω → ℕ := fun ω => ⌊x₀ + ξ₂ ω⌋₊ with hK₂
  set J : Ω → ℕ := fun ω => ⌊ξ ω⌋₊ with hJ
  have mK₁ : Measurable K₁ := (measurable_const.add m₁).nat_floor
  have mK₂ : Measurable K₂ := (measurable_const.add m₂).nat_floor
  have mJ : Measurable J := m.nat_floor
  have hindK : IndepFun K₁ K₂ μ :=
    hind.comp (measurable_const.add measurable_id).nat_floor
      (measurable_const.add measurable_id).nat_floor
  -- real-valued identifications, a.s.
  have e₁ : ∀ᵐ ω ∂μ, (K₁ ω : ℝ) = y₀ + ξ₁ ω := by
    filter_upwards [hy₀] with ω ⟨n, hn⟩
    simp only [hK₁]; rw [hn, Nat.floor_natCast]
  have e₂ : ∀ᵐ ω ∂μ, (K₂ ω : ℝ) = x₀ + ξ₂ ω := by
    filter_upwards [hx₀] with ω ⟨n, hn⟩
    simp only [hK₂]; rw [hn, Nat.floor_natCast]
  have eJ : ∀ᵐ ω ∂μ, (J ω : ℝ) = ξ ω := by
    filter_upwards [hN] with ω ⟨n, hn⟩
    simp only [hJ]; rw [hn, Nat.floor_natCast]
  have hreal : ∀ᵐ ω ∂μ, (K₁ ω : ℝ) + K₂ ω = J ω + (x₀ + y₀) := by
    filter_upwards [e₁, e₂, eJ, hsum] with ω h1 h2 h3 h4
    have h4' : ξ ω = ξ₁ ω + ξ₂ ω := h4
    rw [h1, h2, h3, h4']; ring
  have h1 : ∀ k : ℕ, μ {ω | ξ ω = k} = ENNReal.ofReal (Real.exp (-lam) * lam ^ k / k !) := by
    intro k; simpa using hξ k
  have hJp : ∀ k, μ {ω | J ω = k} = ENNReal.ofReal (Real.exp (-lam) * lam ^ k / k !) := by
    intro k
    rw [← h1 k]
    refine measure_congr_pred (eJ.mono fun ω hω => ?_)
    rw [← hω]; exact_mod_cast Iff.rfl
  -- the shift is a natural number
  have hpos : μ {ω | J ω = 0} ≠ 0 := by
    rw [hJp 0]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  obtain ⟨ω₀, hω₀, hω₀'⟩ := exists_of_pos_ae _ hpos hreal
  have hJ0 : J ω₀ = 0 := hω₀
  set t : ℕ := K₁ ω₀ + K₂ ω₀ with ht
  have hs : x₀ + y₀ = (t : ℝ) := by
    rw [ht]; push_cast; rw [hω₀', hJ0]; simp
  have hsumN : ∀ᵐ ω ∂μ, K₁ ω + K₂ ω = J ω + t := by
    filter_upwards [hreal] with ω hω
    rw [hs] at hω
    exact_mod_cast hω
  obtain ⟨a₁, β, hβ, hform⟩ := reduce K₁ K₂ J mK₁ mK₂ mJ hindK t hsumN lam hlam hJp
  refine ⟨(a₁ : ℝ) - y₀, β, hβ, fun k => ?_⟩
  rw [← hform k]
  refine measure_congr_pred (e₁.mono fun ω hω => ?_)
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, hω]
  constructor <;> intro h <;> linarith

/-- Raikov's theorem in the point-mass formulation (statement B). -/
theorem mainB : B.Statement := by
  intro Ω _ μ _ ξ ξ₁ ξ₂ m m₁ m₂ ⟨lam, hl, hξ⟩ hind hsum
  refine ⟨?_, ?_⟩
  · obtain ⟨c, l, hl', h⟩ := half μ ξ ξ₁ ξ₂ m m₁ m₂ lam hl hξ hind hsum
    exact ⟨c, l, hl', h⟩
  · have hsum' : ξ =ᵐ[μ] ξ₂ + ξ₁ :=
      hsum.trans (Filter.Eventually.of_forall fun ω => by simp [add_comm])
    obtain ⟨c, l, hl', h⟩ := half μ ξ ξ₂ ξ₁ m m₂ m₁ lam hl hξ hind.symm hsum'
    exact ⟨c, l, hl', h⟩

/-- **Raikov's theorem**: if a Poisson variable is a sum of two independent variables, each
summand is a shifted Poisson variable. -/
theorem main : A.Statement := equiv.2 mainB

end TuriMath.Raikov
