import Mathlib.Probability.Distributions.Binomial.Thinning

open MeasureTheory Measure ProbabilityTheory unitInterval

/-! `do_rand` unfolds to `bind` and `dirac`. -/

example (p q : I) :
    (do_rand let x ← Ber(true, false, p); let y ← Ber(true, false, q); return x && y) =
      Ber(true, false, p).bind fun x ↦ Ber(true, false, q).bind fun y ↦ dirac (x && y) := rfl

/-! No σ-algebra has to be discrete: a draw from a discrete measure on `ℝ`. -/

example (a b : ℝ) (p : I) [(Ber(a, b, p)).IsDiscrete] (f : ℝ → ℝ) :
    (do_rand let x ← Ber(a, b, p); let y ← dirac (f x); return y + 1) =
      Ber(a, b, p).map fun x ↦ f x + 1 := by
  rand_norm

/-- info: 'ProbabilityTheory.binomial_thinning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binomial_thinning
