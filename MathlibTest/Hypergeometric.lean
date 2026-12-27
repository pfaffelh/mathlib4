import Mathlib.Probability.Distributions.Hypergeometric

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

/-! Drawing 2 balls from an urn with 3 balls `true` and 2 balls `false`: exactly one is `true` with
probability `3 * 2 / 10`. -/

example : hypergeometric 3 2 2 {1} = 6 / 10 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, hypergeometric_apply_singleton]
  norm_num [Nat.choose]

/-! The space of colours may be uncountable. -/

example (s : Multiset ℝ) (n : ℕ) : (multivariateHypergeometric s n).map (· 0) =
    hypergeometric (s.count 0) (s.card - s.count 0) n :=
  map_multivariateHypergeometric_eval s n 0

/--
info: 'ProbabilityTheory.hypergeometric_apply_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hypergeometric_apply_singleton

/-- info: 'ProbabilityTheory.map_count_drawList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_count_drawList
