# Raikov's theorem

Let `ξ, ξ₁, ξ₂` be real-valued measurable random variables on one probability space, with `ξ` Poisson distributed (rate `r ≥ 0`, law pushed into `ℝ` by `Nat.cast`), `ξ = ξ₁ + ξ₂` almost surely, and `ξ₁, ξ₂` independent. Then each summand is a shifted Poisson variable: for `i = 1, 2` there are a real `cᵢ` and a rate `rᵢ ≥ 0` such that `ξᵢ - cᵢ` is Poisson with rate `rᵢ`. Rate `0` is allowed, and the statement claims no relation between the rates or the shifts.

**Source:** Wikipedia, "Raikov's theorem"; D. A. Raikov, *Doklady Akad. Nauk SSSR* 14 (1937), 9–12; Linnik and Ostrovskii, *Decomposition of Random Variables and Vectors*, Ch. 1; Lukacs, *Characteristic Functions*, 2nd ed., §8.2.
**Status:** verified, Tier 3.

## What is checked

`Theorems/Raikov/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Fubini on the product law of `(ξ₁, ξ₂)` shows that each summand lives on a shifted copy of `ℕ` (`exists_shift`); after shifting to the minimal atoms (`Reduction.lean`) the summands are ℕ-valued with convolution equal to the Poisson weights. Their generating functions `F, G` are then entire (the coefficients are dominated by Poisson weights) with `F * G = exp (λ (z - 1))`, so they have no zeros and have exponential growth. Hence `F = exp g` for an entire `g` (an entire logarithm exists), the real part of `g` is bounded by a linear function, and Borel–Carathéodory together with polynomial-growth Liouville shows `g` is affine. Uniqueness of power series coefficients then gives Poisson coefficients (`Analysis.lean`, `Data.form`). No Hadamard factorization is needed. The proof is done on `B` and transported to `A` through `Equiv.lean`.

Main Mathlib lemmas: `Complex.borelCaratheodory`, `Differentiable.exists_eq_polynomial_eval_of_isBigO_pow`, `Differentiable.isExactOn_univ`, `HasFPowerSeriesAt.eq_formalMultilinearSeries`, `FormalMultilinearSeries.ofScalars`, `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`, `Measure.ae_ae_of_ae_prod`, `indepFun_iff_map_prod_eq_prod_map_map`, `ProbabilityTheory.hasSum_one_poissonMeasure`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
