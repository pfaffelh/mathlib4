/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.Probability.Distributions.Binomial.Thinning
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Splitting and thinning of the Poisson distribution

Colour each of `N ~ Po(r)` balls `true` with probability `q`, independently of each other. Then the
numbers of `true` and of `false` balls are independent and Poisson distributed.

## Main statements

* `poissonMeasure_splitting`: the joint distribution of the numbers of `true` and `false` balls is
  the product of `Po(r * q)` and `Po(r * (1 - q))`.
* `poissonMeasure_thinning`: the number of `true` balls has distribution `Po(r * q)`.
-/

public section

open MeasureTheory Measure unitInterval
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

private lemma poissonMeasure_mul_binomial_apply (r : ℝ≥0) (q : I) (j k : ℕ) :
    Po(r).real {j + k} * Bin(j + k, q).real {j} =
      Po(r * toNNReal q).real {j} * Po(r * toNNReal (σ q)).real {k} := by
  have h1 : ((r * toNNReal q : ℝ≥0) : ℝ) = r * q := rfl
  have h2 : ((r * toNNReal (σ q) : ℝ≥0) : ℝ) = r * (1 - q) := by simp
  have he : Real.exp (-r) = Real.exp (-(r * q)) * Real.exp (-(r * (1 - q))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hf : ((j + k)! : ℝ) = (j + k).choose j * j ! * k ! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial j k).symm
  have hne : ((j + k).choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right j k)).ne'
  rw [binomial_real_singleton, Nat.add_sub_cancel_left, poissonMeasure_real_singleton,
    poissonMeasure_real_singleton, poissonMeasure_real_singleton, h1, h2, he, hf,
    mul_pow, mul_pow]
  field_simp
  ring

/-- **Splitting of the Poisson distribution**: colour each of `N ~ Po(r)` balls `true` with
probability `q`. Then the numbers of `true` and `false` balls are independent, with distributions
`Po(r * q)` and `Po(r * (1 - q))`. -/
theorem poissonMeasure_splitting (r : ℝ≥0) (q : I) :
    (do_rand let N ← Po(r); let X ← Bin(N, q); return (X, N - X) : Measure (ℕ × ℕ)) =
      Po(r * toNNReal q).prod Po(r * toNNReal (σ q)) := by
  refine ext_of_singleton fun ⟨j, k⟩ ↦ ?_
  have h (N : ℕ) : (Bin(N, q).bind fun X ↦ dirac (X, N - X)) {(j, k)} =
      if N - j = k then Bin(N, q) {j} else 0 := by
    rw [IsDiscrete.bind_apply_eq_tsum _ _ (.singleton _), tsum_eq_single j]
    · by_cases hN : N - j = k <;> simp [hN]
    · intro x hx
      simp [hx]
  rw [IsDiscrete.bind_apply_eq_tsum _ _ (.singleton _), ← Set.singleton_prod_singleton,
    prod_prod, tsum_eq_single (j + k)]
  · rw [Set.singleton_prod_singleton, h, ite_eq_left (Nat.add_sub_cancel_left j k)]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul]
    exact poissonMeasure_mul_binomial_apply r q j k
  · intro N hN
    rw [Set.singleton_prod_singleton, h]
    by_cases hk : N - j = k
    · have : N < j := by lia
      simp [binomial_singleton, Nat.choose_eq_zero_of_lt this]
    · simp [hk]

/-- **Thinning of the Poisson distribution**: if each of `N ~ Po(r)` balls is kept with probability
`q`, the number of balls kept has distribution `Po(r * q)`. -/
theorem poissonMeasure_thinning (r : ℝ≥0) (q : I) :
    (do_rand let N ← Po(r); Bin(N, q) : Measure ℕ) = Po(r * toNNReal q) := by
  have h := congrArg (map Prod.fst) (poissonMeasure_splitting r q)
  rw [map_fst_prod, measure_univ, one_smul] at h
  rw [← h]
  rand_norm

end ProbabilityTheory
