/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.Combinatorics.Enumerative.SubMultiset
public import Mathlib.MeasureTheory.MeasurableSpace.List
public import Mathlib.Probability.Distributions.OfMultiset

/-!
# Hypergeometric distributions

An urn is a multiset `s : Multiset ι`, where `ι` is the type of colours. We draw `n` balls without
replacement, i.e. a uniform sub-multiset of `s` of size `n`, and count the balls of each colour.

## Main definitions

* `multivariateHypergeometric s n`: the distribution of the number of balls of each colour.
* `hypergeometric a b n`: the case of two colours, `a` balls `true` and `b` balls `false`. It is the
  distribution of the number of `true`.
* `drawList s n`: `n` successive draws without replacement, in order.

## Main statements

* `multivariateHypergeometric_apply_singleton`: the mass of `m` is
  `∏ i, (s.count i).choose (m i) / s.card.choose n`, where `n = ∑ i, m i`.
* `hypergeometric_apply_singleton`: the probability of `k` balls `true` and `m` balls `false` is
  `a.choose k * b.choose m / (a + b).choose (k + m)`.
* `map_multivariateHypergeometric_eval`: the number of balls of colour `i` has a hypergeometric
  distribution.
* `map_ofList_drawList`: forgetting the order of `n` successive draws gives a uniform sub-multiset.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace ProbabilityTheory

variable {ι κ : Type*} [MeasurableSpace ι] [MeasurableSpace κ]

section Defs

open scoped Classical in
/-- Draw `n` balls without replacement from the urn `s`, and count the balls of each colour. For
`s.card < n`, this is the zero measure. -/
@[expose]
noncomputable def multivariateHypergeometric (s : Multiset ι) (n : ℕ) : Measure (ι → ℕ) := do_rand
  let t ← ofMultiset (s.powersetCard n)
  return fun i ↦ t.count i

/-- The hypergeometric distribution: draw `n` balls without replacement from an urn with `a` balls
`true` and `b` balls `false`, and count the balls `true`. -/
@[expose]
noncomputable def hypergeometric (a b n : ℕ) : Measure ℕ :=
  (multivariateHypergeometric (.replicate a true + .replicate b false) n).map (· true)

end Defs

variable [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]

section Multivariate

open scoped Classical in
lemma multivariateHypergeometric_eq_ofMultiset (s : Multiset ι) (n : ℕ) :
    multivariateHypergeometric s n =
      ofMultiset ((s.powersetCard n).map fun t i ↦ t.count i) := by
  rw [multivariateHypergeometric, IsDiscrete.bind_dirac_eq_map, map_ofMultiset]

lemma isProbabilityMeasure_multivariateHypergeometric {s : Multiset ι} {n : ℕ} (hn : n ≤ s.card) :
    IsProbabilityMeasure (multivariateHypergeometric s n) := by
  classical
  rw [multivariateHypergeometric_eq_ofMultiset]
  refine isProbabilityMeasure_ofMultiset ?_
  rw [← Multiset.card_pos, Multiset.card_map, Multiset.card_powersetCard]
  exact Nat.choose_pos hn

/-- The masses of the multivariate hypergeometric distribution. -/
theorem multivariateHypergeometric_apply_singleton [Fintype ι] [DecidableEq ι] (s : Multiset ι)
    (m : ι → ℕ) :
    multivariateHypergeometric s (∑ i, m i) {m} =
      (∏ i, (s.count i).choose (m i) : ℕ) / (s.card.choose (∑ i, m i) : ℝ≥0∞) := by
  classical
  rw [multivariateHypergeometric_eq_ofMultiset, ofMultiset_apply_singleton,
    ← Multiset.card_filter_powersetCard_count_eq]
  simp only [Multiset.count_map, Multiset.card_map, Multiset.card_powersetCard]
  congr 2
  trans ((s.powersetCard (∑ i, m i)).filter fun t ↦ m = fun i ↦ t.count i).card
  · congr!
  · congr 1
    exact Multiset.filter_congr fun t _ ↦ by rw [eq_comm, funext_iff]

end Multivariate

section TwoColours

private lemma count_true_add_count_false (t : Multiset Bool) :
    t.count true + t.count false = t.card := by
  simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := t) (fun _ _ ↦ Finset.mem_univ _)

lemma map_multivariateHypergeometric_eval_eq_ofMultiset [DecidableEq ι] (s : Multiset ι) (n : ℕ)
    (i : ι) :
    (multivariateHypergeometric s n).map (· i) =
      ofMultiset ((s.powersetCard n).map (Multiset.count i)) := by
  classical
  rw [multivariateHypergeometric, IsDiscrete.bind_dirac_eq_map,
    map_map (measurable_pi_apply i) (by fun_prop), map_ofMultiset]
  congr! 2
  simp only [Function.comp_apply]
  congr!

lemma hypergeometric_eq_ofMultiset (a b n : ℕ) :
    hypergeometric a b n = ofMultiset
      (((.replicate a true + .replicate b false : Multiset Bool).powersetCard n).map
        (Multiset.count true)) :=
  map_multivariateHypergeometric_eval_eq_ofMultiset _ n true

lemma isProbabilityMeasure_hypergeometric {a b n : ℕ} (hn : n ≤ a + b) :
    IsProbabilityMeasure (hypergeometric a b n) := by
  rw [hypergeometric_eq_ofMultiset]
  refine isProbabilityMeasure_ofMultiset ?_
  rw [← Multiset.card_pos, Multiset.card_map, Multiset.card_powersetCard]
  exact Nat.choose_pos (by simpa)

/-- The number of balls of colour `i` has a hypergeometric distribution. -/
theorem map_multivariateHypergeometric_eval [DecidableEq ι] (s : Multiset ι) (n : ℕ) (i : ι) :
    (multivariateHypergeometric s n).map (· i) =
      hypergeometric (s.count i) (s.card - s.count i) n := by
  have h (t : Multiset ι) : (t.map (fun j ↦ decide (j = i))).count true = t.count i := by
    rw [Multiset.count_map, ← Multiset.countP_eq_card_filter, Multiset.count]
    exact Multiset.countP_congr rfl fun j _ ↦ by simp [eq_comm]
  have hs : (.replicate (s.count i) true + .replicate (s.card - s.count i) false) =
      s.map (fun j ↦ decide (j = i)) := by
    ext b
    cases b
    · have := count_true_add_count_false (s.map fun j ↦ decide (j = i))
      rw [h, Multiset.card_map] at this
      simp [Multiset.count_replicate, ← this]
    · simp [Multiset.count_replicate, h]
  rw [map_multivariateHypergeometric_eval_eq_ofMultiset, hypergeometric_eq_ofMultiset, hs,
    Multiset.powersetCard_map, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun t _ ↦ (h t).symm)

/-- **The hypergeometric formula**: in `k + m` draws without replacement from an urn with `a` balls
`true` and `b` balls `false`, the probability of exactly `k` balls `true` is
`a.choose k * b.choose m / (a + b).choose (k + m)`. -/
theorem hypergeometric_apply_singleton (a b k m : ℕ) :
    hypergeometric a b (k + m) {k} =
      (a.choose k * b.choose m : ℕ) / ((a + b).choose (k + m) : ℝ≥0∞) := by
  classical
  have h := Multiset.card_filter_powersetCard_count_eq
    (.replicate a true + .replicate b false : Multiset Bool) (fun c ↦ bif c then k else m)
  simp only [Fintype.sum_bool, Fintype.prod_bool, Bool.cond_true, Bool.cond_false,
    Multiset.count_add, Multiset.count_replicate, ite_true, reduceCtorEq, ite_false, add_zero,
    zero_add] at h
  rw [hypergeometric_eq_ofMultiset, ofMultiset_apply_singleton, ← h]
  simp only [Multiset.count_map, Multiset.card_map, Multiset.card_powersetCard, Multiset.card_add,
    Multiset.card_replicate]
  congr 2
  trans ((Multiset.powersetCard (k + m) (.replicate a true + .replicate b false)).filter
    fun t ↦ k = t.count true).card
  · congr!
  congr 1
  refine Multiset.filter_congr fun t ht ↦ ?_
  have hc := (Multiset.mem_powersetCard.1 ht).2
  have h2 := count_true_add_count_false t
  simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
  lia

end TwoColours

section Ordered

variable [DecidableEq ι]

/-- `n` successive draws without replacement from the urn `s`, in order. -/
@[expose]
noncomputable def drawList : ℕ → Multiset ι → Measure (List ι)
  | 0, _ => dirac []
  | n + 1, s => do_rand
    let a ← ofMultiset s
    let l ← drawList n (s.erase a)
    return a :: l

omit [MeasurableSingletonClass ι] in
lemma drawList_zero (s : Multiset ι) : drawList 0 s = dirac [] := rfl

omit [MeasurableSingletonClass ι] in
lemma drawList_succ (n : ℕ) (s : Multiset ι) :
    drawList (n + 1) s =
      do_rand let a ← ofMultiset s; let l ← drawList n (s.erase a); return a :: l := rfl

private lemma isDiscrete_sFinite_drawList (n : ℕ) :
    ∀ s : Multiset ι, (drawList n s).IsDiscrete ∧ SFinite (drawList n s) := by
  induction n with
  | zero =>
    intro s
    rw [drawList_zero]
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    intro s
    have h1 (s : Multiset ι) := (ih s).1
    have h2 (s : Multiset ι) := (ih s).2
    rw [drawList_succ]
    exact ⟨inferInstance, inferInstance⟩

instance isDiscrete_drawList (n : ℕ) (s : Multiset ι) : (drawList n s).IsDiscrete :=
  (isDiscrete_sFinite_drawList n s).1

instance sFinite_drawList (n : ℕ) (s : Multiset ι) : SFinite (drawList n s) :=
  (isDiscrete_sFinite_drawList n s).2

/-- Forgetting the order of `n` successive draws without replacement gives a uniform sub-multiset
of size `n`. -/
theorem map_ofList_drawList {n : ℕ} {s : Multiset ι} (hn : n ≤ s.card) :
    (drawList n s).map Multiset.ofList = ofMultiset (s.powersetCard n) := by
  induction n generalizing s with
  | zero => simp [drawList_zero, IsDiscrete.map_eq_bind, IsDiscrete.dirac_bind]
  | succ n ih => calc
    _ = (ofMultiset s).bind fun a ↦
        ((drawList n (s.erase a)).map Multiset.ofList).map (a ::ₘ ·) := by
      rw [drawList_succ]
      rand_norm
      simp
    _ = (ofMultiset s).bind fun a ↦ ofMultiset (((s.erase a).powersetCard n).map (a ::ₘ ·)) := by
      congr! 2 with a
      have ha : n ≤ (s.erase a).card := by
        have := Multiset.card_le_card (Multiset.le_cons_erase s a)
        rw [Multiset.card_cons] at this
        lia
      rw [ih ha, map_ofMultiset]
    _ = ofMultiset (s.powersetCard (n + 1)) := by
      rw [ofMultiset_bind_ofMultiset (n := (s.card - 1).choose n),
        Multiset.bind_map_cons_powersetCard_erase, ofMultiset_nsmul _ n.succ_ne_zero]
      intro a ha
      simp [Multiset.card_erase_of_mem ha]

/-- Drawing `n` balls one after the other without replacement, and counting the balls of each
colour, gives the multivariate hypergeometric distribution. -/
theorem map_count_drawList {n : ℕ} {s : Multiset ι} (hn : n ≤ s.card) :
    (drawList n s).map (fun l i ↦ l.count i) = multivariateHypergeometric s n := by
  rw [multivariateHypergeometric, IsDiscrete.bind_dirac_eq_map, ← map_ofList_drawList hn,
    map_map (by fun_prop) (by fun_prop)]
  congr! 1
  ext l i
  simp only [Function.comp_apply, Multiset.coe_count]
  congr!

end Ordered

end ProbabilityTheory
