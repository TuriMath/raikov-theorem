import Mathlib

/-!
# Raikov: analytic core (Euler)

If `p, q ≥ 0` have `p 0, q 0 > 0` and convolve to the Poisson weights `e^{-λ} λ^k / k!`, then
`p k = p 0 β^k / k!`. Proof: the generating functions are entire (`gf`), their product is
`exp (λ (z - 1))`, so they have no zeros and `‖F z‖ ≤ e^{λ‖z‖}/q 0`. Hence `F = exp g` with `g`
entire and `Re g` bounded by a linear function; Borel–Carathéodory and Liouville for polynomial
growth make `g` affine, and uniqueness of power series gives the coefficients.
-/
open scoped NNReal Nat
open FormalMultilinearSeries Finset

namespace TuriMath.Raikov

lemma hasFPowerSeries_top (c : ℕ → ℂ) (h : ∀ r : ℝ≥0, Summable fun k => ‖c k‖ * (r : ℝ) ^ k) :
    HasFPowerSeriesOnBall (ofScalarsSum c) (ofScalars ℂ c) 0 ⊤ := by
  have hrad : (ofScalars ℂ c).radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    simpa using h r
  have := (ofScalars ℂ c).hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [hrad] at this
  exact this

lemma ofScalarsSum_eq (c : ℕ → ℂ) (z : ℂ) : ofScalarsSum c z = ∑' k, c k * z ^ k := by
  rw [ofScalars_sum_eq]; simp

section

variable (lam : ℝ) (p q : ℕ → ℝ)

/-- Each coefficient is dominated by the Poisson weight divided by `q 0`. -/
lemma coef_le (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0)
    (hconv : ∀ k, ∑ ij ∈ antidiagonal k, p ij.1 * q ij.2 = Real.exp (-lam) * lam ^ k / k !)
    (j : ℕ) : p j ≤ Real.exp (-lam) / q 0 * (lam ^ j / j !) := by
  have h1 : p j * q 0 ≤ Real.exp (-lam) * lam ^ j / j ! := by
    rw [← hconv j]
    have : (j, 0) ∈ antidiagonal j := by simp
    exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => p ij.1 * q ij.2)
      (fun i _ => mul_nonneg (hp _) (hq _)) this
  have : Real.exp (-lam) / q 0 * (lam ^ j / j !) = Real.exp (-lam) * lam ^ j / j ! / q 0 := by ring
  rw [this, le_div_iff₀ hq0]; exact h1

/-- Summability of `p k * r ^ k` for real `r ≥ 0`. -/
lemma summable_coef (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (hq0 : 0 < q 0)
    (hconv : ∀ k, ∑ ij ∈ antidiagonal k, p ij.1 * q ij.2 = Real.exp (-lam) * lam ^ k / k !)
    (r : ℝ) (hr : 0 ≤ r) : Summable fun k => p k * r ^ k := by
  have hs : Summable fun k : ℕ => Real.exp (-lam) / q 0 * ((lam * r) ^ k / k !) :=
    (Real.summable_pow_div_factorial (lam * r)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hp k) (pow_nonneg hr k)) (fun k => ?_) hs
  calc p k * r ^ k ≤ Real.exp (-lam) / q 0 * (lam ^ k / k !) * r ^ k :=
        mul_le_mul_of_nonneg_right (coef_le lam p q hp hq hq0 hconv k) (pow_nonneg hr k)
    _ = _ := by rw [mul_pow]; ring


end

/-- Hypotheses of the analytic core. -/
structure Data (lam : ℝ) (p q : ℕ → ℝ) : Prop where
  hlam : 0 ≤ lam
  hp : ∀ k, 0 ≤ p k
  hq : ∀ k, 0 ≤ q k
  hp0 : 0 < p 0
  hq0 : 0 < q 0
  hconv : ∀ k, ∑ ij ∈ antidiagonal k, p ij.1 * q ij.2 = Real.exp (-lam) * lam ^ k / k !

lemma Data.symm {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) : Data lam q p where
  hlam := h.hlam
  hp := h.hq
  hq := h.hp
  hp0 := h.hq0
  hq0 := h.hp0
  hconv k := by
    rw [← h.hconv k, ← Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (s := antidiagonal k)
      (t := antidiagonal k) (f := fun ij => p ij.1 * q ij.2) (g := fun ij => q ij.1 * p ij.2)
      (by intro ij; simp [add_comm]) (by intro ij _; simp [mul_comm])]

lemma Data.summable {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) (r : ℝ) (hr : 0 ≤ r) :
    Summable fun k => p k * r ^ k :=
  summable_coef lam p q h.hp h.hq h.hq0 h.hconv r hr

lemma Data.summable_norm {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) (z : ℂ) :
    Summable fun k => ‖(p k : ℂ) * z ^ k‖ := by
  have := h.summable ‖z‖ (norm_nonneg _)
  refine this.congr fun k => ?_
  simp [abs_of_nonneg (h.hp k)]

/-- The generating function, an entire function. -/
noncomputable def gf (p : ℕ → ℝ) : ℂ → ℂ := ofScalarsSum (fun k => (p k : ℂ))

lemma gf_eq (p : ℕ → ℝ) (z : ℂ) : gf p z = ∑' k, (p k : ℂ) * z ^ k := ofScalarsSum_eq _ z

lemma Data.hasFPowerSeries {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) :
    HasFPowerSeriesOnBall (gf p) (ofScalars ℂ fun k => (p k : ℂ)) 0 ⊤ := by
  apply hasFPowerSeries_top
  intro r
  refine (h.summable r r.2).congr fun k => ?_
  simp [abs_of_nonneg (h.hp k)]

lemma Data.differentiable {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) : Differentiable ℂ (gf p) := by
  intro z
  exact (h.hasFPowerSeries.analyticAt_of_mem (by simp)).differentiableAt

/-- The key identity `F * G = exp (lam (z - 1))`. -/
lemma Data.mul_eq {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) (z : ℂ) :
    gf p z * gf q z = Complex.exp (lam * (z - 1)) := by
  rw [gf_eq, gf_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (h.summable_norm z) (h.symm.summable_norm z)]
  have h1 : ∀ n, ∑ kl ∈ antidiagonal n, (p kl.1 : ℂ) * z ^ kl.1 * ((q kl.2 : ℂ) * z ^ kl.2)
      = (Real.exp (-lam) : ℂ) * ((lam : ℂ) * z) ^ n / n ! := by
    intro n
    have : ∀ kl ∈ antidiagonal n, (p kl.1 : ℂ) * z ^ kl.1 * ((q kl.2 : ℂ) * z ^ kl.2)
        = ((p kl.1 * q kl.2 : ℝ) : ℂ) * z ^ n := by
      intro kl hkl
      rw [HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]; push_cast; ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Complex.ofReal_sum, h.hconv n]
    push_cast; ring
  simp_rw [h1]
  have := (NormedSpace.expSeries_div_hasSum_exp (lam * z : ℂ))
  rw [tsum_congr (fun n => show (Real.exp (-lam) : ℂ) * ((lam : ℂ) * z) ^ n / n ! =
    (Real.exp (-lam) : ℂ) * (((lam : ℂ) * z) ^ n / n !) by ring), tsum_mul_left, this.tsum_eq,
    ← Complex.exp_eq_exp_ℂ]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma Data.ne_zero {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) (z : ℂ) : gf p z ≠ 0 := by
  intro h0
  have := h.mul_eq z
  rw [h0, zero_mul] at this
  exact (Complex.exp_ne_zero _) this.symm

lemma Data.norm_le {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) (z : ℂ) :
    ‖gf p z‖ ≤ Real.exp (lam * ‖z‖) / q 0 := by
  set r := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have e1 : ‖gf p z‖ ≤ ∑' k, p k * r ^ k := by
    rw [gf_eq]
    refine (norm_tsum_le_tsum_norm (h.summable_norm z)).trans (le_of_eq (tsum_congr fun k => ?_))
    simp [abs_of_nonneg (h.hp k), hr]
  have eF : gf p (r : ℂ) = ((∑' k, p k * r ^ k : ℝ) : ℂ) := by
    rw [gf_eq, Complex.ofReal_tsum]; push_cast; rfl
  have eG : gf q (r : ℂ) = ((∑' k, q k * r ^ k : ℝ) : ℂ) := by
    rw [gf_eq, Complex.ofReal_tsum]; push_cast; rfl
  have hprod := h.mul_eq (r : ℂ)
  rw [eF, eG, ← Complex.ofReal_mul] at hprod
  have hprod' : (∑' k, p k * r ^ k) * (∑' k, q k * r ^ k) = Real.exp (lam * (r - 1)) := by
    have : ((lam : ℂ) * ((r : ℂ) - 1)) = ((lam * (r - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp] at hprod
    exact_mod_cast hprod
  have hG : q 0 ≤ ∑' k, q k * r ^ k := by
    have := h.symm.summable r hr0
    simpa using this.le_tsum 0 (fun k _ => mul_nonneg (h.hq k) (pow_nonneg hr0 k))
  have hF0 : 0 ≤ ∑' k, p k * r ^ k := tsum_nonneg fun k => mul_nonneg (h.hp k) (pow_nonneg hr0 k)
  have h3 : (∑' k, p k * r ^ k) * q 0 ≤ Real.exp (lam * (r - 1)) := by
    rw [← hprod']; exact mul_le_mul_of_nonneg_left hG hF0
  have h4 : Real.exp (lam * (r - 1)) ≤ Real.exp (lam * r) :=
    Real.exp_le_exp.2 (by nlinarith [h.hlam])
  refine e1.trans ?_
  rw [le_div_iff₀ h.hq0]
  exact h3.trans h4

/-- An entire logarithm of the generating function. -/
lemma Data.exists_log {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, gf p z = Complex.exp (g z) := by
  have hF := h.differentiable
  have hφ : Differentiable ℂ (fun z => deriv (gf p) z / gf p z) :=
    hF.deriv.div hF (h.ne_zero)
  obtain ⟨g0, hg0⟩ := hφ.isExactOn_univ
  have hg0' : ∀ z, HasDerivAt g0 (deriv (gf p) z / gf p z) z := fun z => hg0 z (Set.mem_univ _)
  have hH : ∀ z, HasDerivAt (fun z => gf p z * Complex.exp (-g0 z)) 0 z := by
    intro z
    have h1 := (hF z).hasDerivAt.mul ((hg0' z).neg.cexp)
    convert h1 using 1
    have := h.ne_zero z
    field_simp
    ring
  have hconst : ∀ z, gf p z * Complex.exp (-g0 z) = gf p 0 * Complex.exp (-g0 0) := by
    intro z
    exact is_const_of_deriv_eq_zero (fun w => (hH w).differentiableAt) (fun w => (hH w).deriv) z 0
  refine ⟨fun z => g0 z - g0 0 + Complex.log (gf p 0), fun z => ?_, fun z => ?_⟩
  · exact ((hg0' z).differentiableAt.sub_const _).add_const _
  · have h1 := hconst z
    have h2 : Complex.exp (Complex.log (gf p 0)) = gf p 0 := Complex.exp_log (h.ne_zero 0)
    simp only [Complex.exp_add, Complex.exp_sub, h2]
    simp only [Complex.exp_neg] at h1
    have := Complex.exp_ne_zero (g0 z)
    have := Complex.exp_ne_zero (g0 0)
    field_simp at h1 ⊢
    linear_combination h1

/-- Real part of the logarithm grows at most linearly. -/
lemma Data.re_le {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) {g : ℂ → ℂ}
    (hg : ∀ z, gf p z = Complex.exp (g z)) (z : ℂ) :
    (g z).re ≤ lam * ‖z‖ - Real.log (q 0) := by
  have h1 := h.norm_le z
  rw [hg z, Complex.norm_exp] at h1
  have : Real.exp (lam * ‖z‖) / q 0 = Real.exp (lam * ‖z‖ - Real.log (q 0)) := by
    rw [Real.exp_sub, Real.exp_log h.hq0]
  rw [this] at h1
  exact Real.exp_le_exp.1 h1

/-- An entire function `g` whose real part is bounded by a linear function is affine. -/
lemma affine_of_re_le {g : ℂ → ℂ} (hg : Differentiable ℂ g) (A B : ℝ) (hA : 0 ≤ A)
    (hre : ∀ z, (g z).re ≤ A * ‖z‖ + B) : ∃ a b : ℂ, ∀ z, g z = a + b * z := by
  have hbig : g =O[Bornology.cobounded ℂ] (· ^ 1 : ℂ → ℂ) := by
    refine Asymptotics.IsBigO.of_bound (2 * (2 * A + |B| + 1) + 3 * ‖g 0‖) ?_
    have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop 1
    filter_upwards [hev] with z hz
    set R := 2 * ‖z‖ with hR
    set M := 2 * A * ‖z‖ + |B| + 1 with hM
    have hM0 : 0 < M := by positivity
    have hR0 : 0 < R := by positivity
    have hzR : z ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w | w.re ≤ M} := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      show (g w).re ≤ M
      have := hre w
      nlinarith [le_abs_self B, norm_nonneg w]
    have := Complex.borelCaratheodory hM0 hg.differentiableOn hmaps hR0 hzR
    have hd : R - ‖z‖ = ‖z‖ := by rw [hR]; ring
    rw [hd] at this
    have hz0 : 0 < ‖z‖ := by linarith
    have e1 : 2 * M * ‖z‖ / ‖z‖ = 2 * M := by field_simp
    have e2 : ‖g 0‖ * (R + ‖z‖) / ‖z‖ = 3 * ‖g 0‖ := by rw [hR]; field_simp; ring
    rw [e1, e2] at this
    simp only [pow_one]
    have : ‖g z‖ ≤ 2 * M + 3 * ‖g 0‖ := this
    have h2 : 2 * M + 3 * ‖g 0‖ ≤ (2 * (2 * A + |B| + 1) + 3 * ‖g 0‖) * ‖z‖ := by
      rw [hM]; nlinarith [abs_nonneg B, norm_nonneg (g 0)]
    linarith
  obtain ⟨P, hP, hgP⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow hbig
  refine ⟨P.coeff 0, P.coeff 1, fun z => ?_⟩
  rw [hgP]; show Polynomial.eval z P = _
  rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
  simp [Finset.sum_range_succ]

lemma ofScalarsSum_exp (a b z : ℂ) :
    ofScalarsSum (fun k : ℕ => Complex.exp a * (b ^ k / k !)) z = Complex.exp (a + b * z) := by
  rw [ofScalarsSum_eq]
  have := NormedSpace.expSeries_div_hasSum_exp (b * z)
  rw [Complex.exp_add, ← Complex.exp_eq_exp_ℂ] at *
  rw [← this.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mul_pow]; ring

/-- The analytic core: the factors have Poisson form. -/
theorem Data.form {lam : ℝ} {p q : ℕ → ℝ} (h : Data lam p q) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ k, p k = p 0 * β ^ k / k ! := by
  obtain ⟨g, hgd, hg⟩ := h.exists_log
  obtain ⟨a, b, hab⟩ := affine_of_re_le hgd lam (-Real.log (q 0)) h.hlam
    (fun z => by have := h.re_le hg z; linarith)
  have hgf : gf p = ofScalarsSum (fun k : ℕ => Complex.exp a * (b ^ k / k !)) := by
    funext z
    rw [ofScalarsSum_exp, hg z, hab z]
  have hser : HasFPowerSeriesOnBall (ofScalarsSum (fun k : ℕ => Complex.exp a * (b ^ k / k !)))
      (ofScalars ℂ (fun k : ℕ => Complex.exp a * (b ^ k / k !))) 0 ⊤ := by
    apply hasFPowerSeries_top
    intro r
    have hs := (Real.summable_pow_div_factorial (‖b‖ * r)).mul_left ‖Complex.exp a‖
    refine hs.congr fun k => ?_
    simp [mul_pow]
    ring
  have h1 := h.hasFPowerSeries
  rw [hgf] at h1
  have heq := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries hser.hasFPowerSeriesAt
  have hc : (fun k => (p k : ℂ)) = fun k : ℕ => Complex.exp a * (b ^ k / k !) :=
    ofScalars_series_injective ℂ ℂ heq
  have hck : ∀ k, (p k : ℂ) = Complex.exp a * (b ^ k / k !) := fun k => congrFun hc k
  have h0 : (p 0 : ℂ) = Complex.exp a := by simpa using hck 0
  have h1' : (p 1 : ℂ) = Complex.exp a * b := by simpa using hck 1
  have hb : b = ((p 1 / p 0 : ℝ) : ℂ) := by
    have hne : (p 0 : ℂ) ≠ 0 := by exact_mod_cast h.hp0.ne'
    rw [h0] at hne
    push_cast
    rw [h0, h1']
    field_simp
  refine ⟨p 1 / p 0, div_nonneg (h.hp 1) h.hp0.le, fun k => ?_⟩
  have : (p k : ℂ) = ((p 0 * (p 1 / p 0) ^ k / k ! : ℝ) : ℂ) := by
    rw [hck k]; push_cast; rw [← h0, hb]; push_cast; ring
  exact_mod_cast this

end TuriMath.Raikov
