/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.DiscreteMeasure.Do
public import Mathlib.Probability.Distributions.Uniform

/-!
# Drawing from a multiset

`ofMultiset s` is the distribution of a uniform draw from the multiset `s`. We show how it behaves
under `map` and `bind`.

## Main statements

* `ofMultiset_eq_smul_sum`: `ofMultiset s` is the normalised sum of the Dirac measures at the
  elements of `s`, with multiplicity.
* `lintegral_ofMultiset`: the integral is the average over the elements of `s`.
* `map_ofMultiset`: the image of `ofMultiset s` is `ofMultiset (s.map f)`.
* `ofMultiset_bind_ofMultiset`: drawing `a` from `s` and then drawing from `t a` is the same as
  drawing from `s.bind t`, if all `t a` have the same size.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma ofMultiset_eq_smul_sum (s : Multiset α) :
    ofMultiset s = (s.card : ℝ≥0∞)⁻¹ • (s.map dirac).sum := by
  classical
  rw [ofMultiset, Finset.sum_multiset_map_count, Finset.smul_sum]
  refine Finset.sum_congr (by congr!) fun a _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, div_eq_mul_inv, mul_comm]

@[simp]
lemma ofMultiset_zero : ofMultiset (0 : Multiset α) = 0 := by simp [ofMultiset_eq_smul_sum]

@[simp]
lemma ofMultiset_singleton (a : α) : ofMultiset {a} = dirac a := by simp [ofMultiset_eq_smul_sum]

instance isDiscrete_ofMultiset (s : Multiset α) : (ofMultiset s).IsDiscrete := by
  rw [ofMultiset]
  infer_instance

lemma sum_map_dirac_apply_univ (s : Multiset α) : (s.map dirac).sum Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, add_comm]

lemma isProbabilityMeasure_ofMultiset {s : Multiset α} (hs : s ≠ 0) :
    IsProbabilityMeasure (ofMultiset s) :=
  ⟨by
    rw [ofMultiset_eq_smul_sum, smul_apply, sum_map_dirac_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (by simpa) (by simp)]⟩

instance isFiniteMeasure_ofMultiset (s : Multiset α) : IsFiniteMeasure (ofMultiset s) := by
  by_cases hs : s = 0
  · rw [hs, ofMultiset_zero]
    infer_instance
  · have := isProbabilityMeasure_ofMultiset hs
    infer_instance

/-- Repeating a multiset does not change the distribution of a draw. -/
lemma ofMultiset_nsmul (s : Multiset α) {n : ℕ} (hn : n ≠ 0) :
    ofMultiset (n • s) = ofMultiset s := by
  rw [ofMultiset_eq_smul_sum, ofMultiset_eq_smul_sum, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.card_nsmul, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, Nat.cast_mul,
    ENNReal.mul_inv (by simp [hn]) (by simp), mul_right_comm,
    ENNReal.inv_mul_cancel (by simpa) (by simp), one_mul]

variable [MeasurableSingletonClass α]

lemma lintegral_ofMultiset (s : Multiset α) (g : α → ℝ≥0∞) :
    ∫⁻ a, g a ∂ofMultiset s = (s.card : ℝ≥0∞)⁻¹ * (s.map g).sum := by
  rw [ofMultiset_eq_smul_sum, lintegral_smul_measure, smul_eq_mul]
  congr 1
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [lintegral_add_measure, ih]

lemma ofMultiset_bind (s : Multiset α) (f : α → Measure β) :
    (ofMultiset s).bind f = (s.card : ℝ≥0∞)⁻¹ • (s.map f).sum := by
  ext t ht
  rw [bind_apply ht (IsDiscrete.aemeasurable _ f), lintegral_ofMultiset, smul_apply, smul_eq_mul]
  congr 1
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- The image of a draw from `s` is a draw from the image of `s`. -/
lemma map_ofMultiset (s : Multiset α) (f : α → β) :
    (ofMultiset s).map f = ofMultiset (s.map f) := by
  rw [IsDiscrete.map_eq_bind, ofMultiset_bind, ofMultiset_eq_smul_sum, Multiset.card_map,
    Multiset.map_map]
  rfl

/-- Drawing `a` from `s` and then drawing from `t a` is the same as drawing from `s.bind t`, if all
`t a` have the same size. -/
lemma ofMultiset_bind_ofMultiset (s : Multiset α) (t : α → Multiset β) {n : ℕ}
    (ht : ∀ a ∈ s, (t a).card = n) :
    ((ofMultiset s).bind fun a ↦ ofMultiset (t a)) = ofMultiset (s.bind t) := by
  have hc : (s.bind t).card = s.card * n := by
    rw [Multiset.card_bind, Multiset.map_congr (f := Multiset.card ∘ t) (g := fun _ ↦ n) rfl ht]
    simp
  have hsum : (s.map fun a ↦ ofMultiset (t a)).sum =
      (n : ℝ≥0∞)⁻¹ • ((s.bind t).map dirac).sum := by
    clear hc
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun b hb ↦ ht b (Multiset.mem_cons_of_mem hb),
        Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, smul_add, ofMultiset_eq_smul_sum,
        ht a (Multiset.mem_cons_self a s)]
  rw [ofMultiset_bind, hsum, ofMultiset_eq_smul_sum, hc, smul_smul, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp)]

end MeasureTheory.Measure
