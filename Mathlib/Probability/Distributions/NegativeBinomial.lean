/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.Probability.Distributions.Binomial.Thinning
public import Mathlib.Probability.Distributions.Geometric

/-!
# Geometric and negative binomial distributions as random experiments

Perform independent trials with success probability `p`. Mathlib's `geometricMeasure p` is the
distribution of the number of failures before the first success.

## Main definitions

* `geometricTrials p`: the number of trials up to and including the first success.
* `negativeBinomial p r`: the number of failures before the `r`-th success.
* `negativeBinomialTrials p r`: the number of trials up to and including the `r`-th success.

## Main statements

* `geometricMeasure_eq_bind`, `geometricTrials_eq_bind`: perform one trial, stop on success, and on
  failure start again.
* `negativeBinomial_add`: the sum of independent negative binomial random variables with the same
  `p` is negative binomial.
* `negativeBinomial_apply_singleton`: the masses of the negative binomial distribution.
-/

public section

open MeasureTheory Measure unitInterval
open scoped ENNReal

namespace ProbabilityTheory

variable {p : I}

/-- Perform one trial, and on failure start again: the number of failures before the first
success. -/
theorem geometricMeasure_eq_bind (hp : p ≠ 0) :
    geometricMeasure p = do_rand
      let X ← Ber(true, false, p)
      if X then return 0
      else
        let Y ← geometricMeasure p
        return Y + 1 := by
  refine ext_of_measureReal_singleton fun n ↦ ?_
  rw [bernoulliMeasure_bind_real_apply]
  simp only [reduceIte, Bool.false_eq_true]
  rw [IsDiscrete.bind_dirac_eq_map, map_measureReal_apply .of_discrete (.singleton n),
    geometricMeasure_real_singleton hp]
  cases n with
  | zero =>
    rw [show (fun x : ℕ ↦ x + 1) ⁻¹' {0} = ∅ by ext; simp]
    simp
  | succ n =>
    rw [show (fun x : ℕ ↦ x + 1) ⁻¹' {n + 1} = {n} by ext; simp, geometricMeasure_real_singleton hp]
    simp [pow_succ]
    ring

section Trials

/-- The number of trials up to and including the first success. -/
@[expose]
noncomputable def geometricTrials (p : I) : Measure ℕ := (geometricMeasure p).map (· + 1)

instance isProbabilityMeasure_geometricTrials : IsProbabilityMeasure (geometricTrials p) := by
  rw [geometricTrials]
  infer_instance

@[simp]
lemma geometricTrials_apply_zero (p : I) : geometricTrials p {0} = 0 := by
  rw [geometricTrials, map_apply .of_discrete (.singleton 0),
    show (fun x : ℕ ↦ x + 1) ⁻¹' {0} = ∅ by ext; simp, measure_empty]

lemma geometricTrials_apply_succ (hp : p ≠ 0) (k : ℕ) :
    geometricTrials p {k + 1} = ENNReal.ofReal ((1 - p) ^ k * p) := by
  rw [geometricTrials, map_apply .of_discrete (.singleton _),
    show (fun x : ℕ ↦ x + 1) ⁻¹' {k + 1} = {k} by ext; simp, geometricMeasure_singleton hp]

/-- Perform one trial, stop on success, and on failure start again: the number of trials up to and
including the first success. -/
theorem geometricTrials_eq_bind (hp : p ≠ 0) :
    geometricTrials p = do_rand
      let X ← Ber(true, false, p)
      if X then return 1
      else
        let Y ← geometricTrials p
        return Y + 1 := by
  conv_lhs => rw [geometricTrials, geometricMeasure_eq_bind hp]
  rw [Measure.map_bind .of_discrete .of_discrete]
  refine congrArg _ (funext fun x ↦ ?_)
  cases x
  · simp only [Bool.false_eq_true, reduceIte, geometricTrials]
    rand_norm
  · simp

end Trials

section NegativeBinomial

/-- The number of failures before the `r`-th success in independent trials with success probability
`p`: the sum of `r` independent geometric random variables. -/
@[expose]
noncomputable def negativeBinomial (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | r + 1 => do_rand
    let X ← geometricMeasure p
    let Y ← negativeBinomial p r
    return X + Y

lemma negativeBinomial_zero (p : I) : negativeBinomial p 0 = dirac 0 := rfl

lemma negativeBinomial_succ (p : I) (r : ℕ) :
    negativeBinomial p (r + 1) =
      do_rand let X ← geometricMeasure p; let Y ← negativeBinomial p r; return X + Y := rfl

instance isProbabilityMeasure_negativeBinomial (r : ℕ) :
    IsProbabilityMeasure (negativeBinomial p r) := by
  induction r with
  | zero =>
    rw [negativeBinomial_zero]
    infer_instance
  | succ r ih =>
    rw [negativeBinomial_succ]
    infer_instance

@[simp]
lemma negativeBinomial_one (p : I) : negativeBinomial p 1 = geometricMeasure p := by
  rw [negativeBinomial_succ, negativeBinomial_zero]
  rand_norm
  simp only [add_zero, bind_dirac]

/-- The sum of independent negative binomial random variables with the same `p` is negative
binomial. -/
theorem negativeBinomial_add (p : I) (r s : ℕ) :
    (do_rand let X ← negativeBinomial p r; let Y ← negativeBinomial p s; return X + Y) =
      negativeBinomial p (r + s) := by
  induction r with
  | zero => simp [negativeBinomial_zero, IsDiscrete.dirac_bind, bind_dirac]
  | succ r ih =>
    rw [Nat.add_right_comm, negativeBinomial_succ, negativeBinomial_succ, ← ih]
    rand_norm
    simp only [add_assoc]

/-- The masses of a sum of independent random variables. -/
lemma bind_bind_dirac_add_apply_singleton (μ ν : Measure ℕ) [SFinite μ] [SFinite ν] (k : ℕ) :
    (do_rand let X ← μ; let Y ← ν; return X + Y : Measure ℕ) {k} =
      ∑ x ∈ Finset.range (k + 1), μ {x} * ν {k - x} := by
  have h (x : ℕ) : (ν.bind fun Y ↦ dirac (x + Y)) {k} = if x ≤ k then ν {k - x} else 0 := by
    rw [IsDiscrete.bind_dirac_eq_map, map_apply .of_discrete (.singleton k)]
    split_ifs with hx
    · congr 1
      ext y
      simp
      lia
    · rw [show (fun y ↦ x + y) ⁻¹' {k} = ∅ by ext y; simp; lia, measure_empty]
  rw [IsDiscrete.bind_apply_eq_tsum _ _ (.singleton k),
    tsum_eq_sum (s := Finset.range (k + 1)) fun x hx ↦ by simp at hx; simp [h, hx]]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [h, ite_eq_left (by simpa [Nat.lt_succ_iff] using hx)]

/-- The masses of the negative binomial distribution. -/
theorem negativeBinomial_apply_singleton (hp : p ≠ 0) (r k : ℕ) :
    negativeBinomial p (r + 1) {k} =
      (k + r).choose r * ENNReal.ofReal p ^ (r + 1) * ENNReal.ofReal (1 - p) ^ k := by
  have hg (n : ℕ) :
      geometricMeasure p {n} = ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ n := by
    rw [geometricMeasure_singleton hp, mul_comm, ENNReal.ofReal_mul (unitInterval.nonneg p),
      ENNReal.ofReal_pow (unitInterval.one_sub_nonneg p)]
  induction r generalizing k with
  | zero => simp [hg]
  | succ r ih =>
    rw [negativeBinomial_succ, bind_bind_dirac_add_apply_singleton]
    have h : ∀ x ∈ Finset.range (k + 1),
        geometricMeasure p {x} * negativeBinomial p (r + 1) {k - x} =
          ((k - x + r).choose r : ℝ≥0∞) *
            (ENNReal.ofReal p ^ (r + 2) * ENNReal.ofReal (1 - p) ^ k) := by
      intro x hx
      have hx : x ≤ k := by simpa [Nat.lt_succ_iff] using hx
      have hk : ENNReal.ofReal (1 - p) ^ k =
          ENNReal.ofReal (1 - p) ^ x * ENNReal.ofReal (1 - p) ^ (k - x) := by
        rw [← pow_add, Nat.add_sub_cancel' hx]
      rw [hg, ih, hk]
      ring
    have hs : ∑ x ∈ Finset.range (k + 1), (k - x + r).choose r = (k + r + 1).choose (r + 1) := by
      rw [← Nat.sum_range_add_choose, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx : x ≤ k := by simpa [Nat.lt_succ_iff] using hx
      congr 2
      lia
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Nat.cast_sum, hs, ← add_assoc k r 1]
    ring

/-- The number of trials up to and including the `r`-th success. -/
@[expose]
noncomputable def negativeBinomialTrials (p : I) (r : ℕ) : Measure ℕ :=
  (negativeBinomial p r).map (· + r)

lemma negativeBinomialTrials_zero (p : I) : negativeBinomialTrials p 0 = dirac 0 := by
  simp [negativeBinomialTrials, negativeBinomial_zero]

theorem negativeBinomialTrials_succ (p : I) (r : ℕ) :
    negativeBinomialTrials p (r + 1) =
      do_rand let X ← geometricTrials p; let Y ← negativeBinomialTrials p r; return X + Y := by
  rw [negativeBinomialTrials, negativeBinomialTrials, geometricTrials, negativeBinomial_succ]
  rand_norm
  congr! 5
  lia

end NegativeBinomial

end ProbabilityTheory
