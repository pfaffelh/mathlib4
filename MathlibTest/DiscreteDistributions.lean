import Mathlib.Probability.Distributions.Hypergeometric
import Mathlib.Probability.Distributions.Multinomial
import Mathlib.Probability.Distributions.NegativeBinomial
import Mathlib.Probability.Distributions.Poisson.Thinning

open MeasureTheory Measure ProbabilityTheory

/-! Results on discrete distributions which are derived from `do`-notation. -/

/--
info: 'ProbabilityTheory.multinomial_recolour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms multinomial_recolour

/--
info: 'ProbabilityTheory.multinomial_apply_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms multinomial_apply_singleton

/--
info: 'ProbabilityTheory.map_multinomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms map_multinomial_eval

/--
info: 'ProbabilityTheory.binomial_eq_map_count_iidList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms binomial_eq_map_count_iidList

/--
info: 'ProbabilityTheory.geometricTrials_eq_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms geometricTrials_eq_bind

/--
info: 'ProbabilityTheory.negativeBinomial_apply_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms negativeBinomial_apply_singleton

/--
info: 'ProbabilityTheory.poissonMeasure_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms poissonMeasure_splitting

/--
info: 'ProbabilityTheory.poissonMeasure_thinning' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms poissonMeasure_thinning

/--
info: 'ProbabilityTheory.map_multivariateHypergeometric_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms map_multivariateHypergeometric_eval
