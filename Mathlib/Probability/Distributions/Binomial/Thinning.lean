/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.DiscreteMeasure.Do
public import Mathlib.Probability.Distributions.Binomial

/-!
# The binomial distribution as a random experiment

We describe `Bin(n, p)` by independent trials, written in `do`-notation, and derive sums and
thinning from the monad laws for discrete measures. A trial with success probability `p` is
`Ber(true, false, p)`.

## Main statements

* `binomial_succ`: `Bin(n + 1, p)` is one trial, followed by `n` further trials.
* `binomial_add`: the sum of independent binomial random variables with the same `p` is binomial.
* `binomial_thinning`: if each of the successes in `n` trials with success probability `p` is kept
  with probability `q`, the number of successes kept has distribution `Bin(n, p * q)`.
-/

public section

open MeasureTheory Measure unitInterval
open scoped ENNReal

namespace ProbabilityTheory

lemma bernoulliMeasure_bind {α : Type*} [MeasurableSpace α] (p : I) (f : Bool → Measure α) :
    Ber(true, false, p).bind f = toNNReal p • f true + toNNReal (σ p) • f false := by
  ext s hs
  rw [bind_apply hs .of_discrete, bernoulliMeasure_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure]
  simp

lemma bernoulliMeasure_bind_real_apply {α : Type*} [MeasurableSpace α] (p : I)
    (f : Bool → Measure α) [∀ b, IsFiniteMeasure (f b)] (s : Set α) :
    (Ber(true, false, p).bind f).real s = p * (f true).real s + (1 - p) * (f false).real s := by
  rw [bernoulliMeasure_bind, measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply]
  simp

/-- Two independent trials both succeed with probability `p * q`. -/
lemma bernoulliMeasure_and (p q : I) :
    (do_rand let X ← Ber(true, false, p); let Y ← Ber(true, false, q); return X && Y) =
      Ber(true, false, p * q) := by
  refine ext_of_measureReal_singleton fun b ↦ ?_
  rw [bernoulliMeasure_bind_real_apply, bernoulliMeasure_bind_real_apply,
    bernoulliMeasure_bind_real_apply]
  cases b
  · simp
    ring
  · simp

/-- `n + 1` trials are one trial, followed by `n` further trials. -/
theorem binomial_succ (n : ℕ) (p : I) :
    Bin(n + 1, p) =
      do_rand let X ← Ber(true, false, p); let Y ← Bin(n, p); return X.toNat + Y := by
  refine ext_of_measureReal_singleton fun k ↦ ?_
  rw [bernoulliMeasure_bind_real_apply, IsDiscrete.bind_dirac_eq_map, IsDiscrete.bind_dirac_eq_map,
    map_measureReal_apply .of_discrete (.singleton k),
    map_measureReal_apply .of_discrete (.singleton k),
    show (fun Y ↦ false.toNat + Y) ⁻¹' {k} = {k} by ext; simp]
  cases k with
  | zero =>
    rw [show (fun Y ↦ true.toNat + Y) ⁻¹' {0} = ∅ by ext; simp]
    simp [pow_succ']
  | succ k =>
    rw [show (fun Y ↦ true.toNat + Y) ⁻¹' {k + 1} = {k} by ext; simp; lia]
    simp only [binomial_real_singleton, Nat.choose_succ_succ, Nat.cast_add]
    rcases lt_or_ge k n with hk | hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
      rw [show k + m + 1 + 1 - (k + 1) = m + 1 by lia, show k + m + 1 - k = m + 1 by lia,
        show k + m + 1 - (k + 1) = m by lia]
      ring
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hk), Nat.sub_eq_zero_of_le hk]
      ring

/-- The sum of independent binomial random variables with the same `p` is binomial. -/
theorem binomial_add (n m : ℕ) (p : I) :
    (do_rand let X ← Bin(n, p); let Y ← Bin(m, p); return X + Y) = Bin(n + m, p) := by
  induction n with
  | zero => rw [binomial_zero, IsDiscrete.dirac_bind]; simp [bind_dirac]
  | succ n ih =>
    rw [Nat.add_right_comm, binomial_succ, binomial_succ, ← ih]
    rand_norm
    simp only [add_assoc]

/-- Thinning after a single trial. -/
lemma bernoulliMeasure_bind_binomial (p q : I) :
    (do_rand let X ← Ber(true, false, p); Bin(X.toNat, q) : Measure ℕ) =
      do_rand let Z ← Ber(true, false, p * q); return Z.toNat := by
  rw [← bernoulliMeasure_and]
  rand_norm
  congr! 2 with X
  cases X
  · simp [binomial_zero]
  · rw [Bool.toNat_true, ← zero_add 1, binomial_succ, binomial_zero]
    rand_norm
    simp

/-- **Thinning of the binomial distribution**: if each of the successes in `n` trials with success
probability `p` is kept with probability `q`, the number of successes kept has distribution
`Bin(n, p * q)`. -/
theorem binomial_thinning (n : ℕ) (p q : I) :
    (do_rand let X ← Bin(n, p); Bin(X, q) : Measure ℕ) = Bin(n, p * q) := by
  induction n with
  | zero => simp only [binomial_zero, IsDiscrete.dirac_bind]
  | succ n ih => calc
    _ = do_rand
          let X ← Ber(true, false, p)
          let Y ← Bin(n, p)
          let U ← Bin(X.toNat, q)
          let V ← Bin(Y, q)
          return U + V := by
      rw [binomial_succ]; rand_norm; simp only [binomial_add]
    _ = do_rand
          let U ← (do_rand let X ← Ber(true, false, p); Bin(X.toNat, q) : Measure ℕ)
          let V ← (do_rand let Y ← Bin(n, p); Bin(Y, q) : Measure ℕ)
          return U + V := by
      rand_norm
      congr! 2 with X
      exact IsDiscrete.bind_comm _ _ _
    _ = Bin(n + 1, p * q) := by
      rw [bernoulliMeasure_bind_binomial, ih, binomial_succ]; rand_norm

end ProbabilityTheory
