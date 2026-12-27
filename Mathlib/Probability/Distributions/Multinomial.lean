/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.MeasurableSpace.List
public import Mathlib.Probability.Distributions.Binomial.Thinning

/-!
# Sampling with replacement and the multinomial distribution

## Main definitions

* `iidList μ n`: the list of `n` independent draws from `μ`.
* `recolour K l`: replace every element `a` of the list `l` by an independent draw from `K a`.
* `multinomial μ n`: the counts of the elements in `n` independent draws from `μ`.

## Main statements

* `iidList_bind_recolour`: recolouring `n` independent draws from `μ` gives `n` independent draws
  from `μ.bind K`.
* `multinomial_recolour`, `multinomial_merge`: hence the counts of the new colours are multinomial.
* `map_multinomial_eval`: the number of draws equal to `i` is binomial.
* `multinomial_apply_singleton`: the masses of the multinomial distribution.
* `binomial_eq_map_count_iidList`: `Bin(n, p)` is the number of successes in `n` independent trials.
-/

public section

open MeasureTheory Measure unitInterval
open scoped ENNReal

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

section Defs

/-- The list of `n` independent draws from `μ`. -/
@[expose]
noncomputable def iidList (μ : Measure α) : ℕ → Measure (List α)
  | 0 => dirac []
  | n + 1 => do_rand
    let a ← μ
    let l ← iidList μ n
    return a :: l

/-- Replace every element `a` of a list by an independent draw from `K a`. -/
@[expose]
noncomputable def recolour (K : α → Measure β) : List α → Measure (List β)
  | [] => dirac []
  | a :: l => do_rand
    let b ← K a
    let l' ← recolour K l
    return b :: l'

open scoped Classical in
/-- The multinomial distribution: the number of times each `a` appears in `n` independent draws from
`μ`. -/
@[expose]
noncomputable def multinomial (μ : Measure α) (n : ℕ) : Measure (α → ℕ) := do_rand
  let l ← iidList μ n
  return fun a ↦ l.count a

lemma iidList_zero (μ : Measure α) : iidList μ 0 = dirac [] := rfl

lemma iidList_succ (μ : Measure α) (n : ℕ) :
    iidList μ (n + 1) = do_rand let a ← μ; let l ← iidList μ n; return a :: l := rfl

omit [MeasurableSpace α] in
lemma recolour_nil (K : α → Measure β) : recolour K [] = dirac [] := rfl

omit [MeasurableSpace α] in
lemma recolour_cons (K : α → Measure β) (a : α) (l : List α) :
    recolour K (a :: l) = do_rand let b ← K a; let l' ← recolour K l; return b :: l' := rfl

end Defs

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β]

section Instances

variable (μ : Measure α) [μ.IsDiscrete] [SFinite μ]
  (K : α → Measure β) [∀ a, (K a).IsDiscrete] [∀ a, SFinite (K a)]

private lemma isDiscrete_sFinite_iidList (n : ℕ) :
    (iidList μ n).IsDiscrete ∧ SFinite (iidList μ n) := by
  induction n with
  | zero =>
    rw [iidList_zero]
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    have := ih.1
    have := ih.2
    rw [iidList_succ]
    exact ⟨inferInstance, inferInstance⟩

instance isDiscrete_iidList (n : ℕ) : (iidList μ n).IsDiscrete :=
  (isDiscrete_sFinite_iidList μ n).1

instance sFinite_iidList (n : ℕ) : SFinite (iidList μ n) := (isDiscrete_sFinite_iidList μ n).2

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma isDiscrete_sFinite_recolour (l : List α) :
    (recolour K l).IsDiscrete ∧ SFinite (recolour K l) := by
  induction l with
  | nil =>
    rw [recolour_nil]
    exact ⟨inferInstance, inferInstance⟩
  | cons a l ih =>
    have := ih.1
    have := ih.2
    rw [recolour_cons]
    exact ⟨inferInstance, inferInstance⟩

instance isDiscrete_recolour (l : List α) : (recolour K l).IsDiscrete :=
  (isDiscrete_sFinite_recolour K l).1

instance sFinite_recolour (l : List α) : SFinite (recolour K l) :=
  (isDiscrete_sFinite_recolour K l).2

end Instances

section Probability

variable (μ : Measure α) [μ.IsDiscrete] [IsProbabilityMeasure μ]

instance isProbabilityMeasure_iidList (n : ℕ) : IsProbabilityMeasure (iidList μ n) := by
  induction n with
  | zero =>
    rw [iidList_zero]
    infer_instance
  | succ n ih =>
    rw [iidList_succ]
    infer_instance

instance isProbabilityMeasure_multinomial (n : ℕ) : IsProbabilityMeasure (multinomial μ n) := by
  rw [multinomial]
  infer_instance

end Probability

section Recolour

variable (μ : Measure α) [μ.IsDiscrete] [SFinite μ]

/-- Recolouring `n` independent draws from `μ` gives `n` independent draws from `μ.bind K`. -/
theorem iidList_bind_recolour (K : α → Measure β) [∀ a, (K a).IsDiscrete] [∀ a, SFinite (K a)]
    (n : ℕ) : (iidList μ n).bind (recolour K) = iidList (μ.bind K) n := by
  induction n with
  | zero => rw [iidList_zero, iidList_zero, IsDiscrete.dirac_bind, recolour_nil]
  | succ n ih =>
    rw [iidList_succ, iidList_succ, ← ih]
    rand_norm
    congr! 2 with a
    simp only [recolour_cons]
    exact IsDiscrete.bind_comm _ _ _

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma recolour_dirac (g : α → β) (l : List α) :
    recolour (fun a ↦ dirac (g a)) l = dirac (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [recolour_cons, ih]
    rand_norm
    rfl

lemma map_iidList (g : α → β) (n : ℕ) : (iidList μ n).map (List.map g) = iidList (μ.map g) n := by
  rw [← IsDiscrete.bind_dirac_eq_map μ g, ← iidList_bind_recolour,
    funext (recolour_dirac g), IsDiscrete.bind_dirac_eq_map]

lemma multinomial_eq_map [DecidableEq α] (n : ℕ) :
    multinomial μ n = (iidList μ n).map fun l a ↦ l.count a := by
  rw [multinomial, IsDiscrete.bind_dirac_eq_map]
  congr!

/-- Give each of `n` independent draws `a` from `μ` a new colour with distribution `K a`. Then the
counts of the new colours are multinomial with parameters `μ.bind K` and `n`. -/
theorem multinomial_recolour [DecidableEq β] (K : α → Measure β) [∀ a, (K a).IsDiscrete]
    [∀ a, SFinite (K a)] (n : ℕ) :
    ((iidList μ n).bind (recolour K)).map (fun l b ↦ l.count b) = multinomial (μ.bind K) n := by
  rw [iidList_bind_recolour, multinomial_eq_map]

/-- Merging colours along `g`. -/
theorem multinomial_merge [DecidableEq β] (g : α → β) (n : ℕ) :
    (iidList μ n).map (fun l b ↦ (l.map g).count b) = multinomial (μ.map g) n := by
  rw [multinomial_eq_map, ← map_iidList, IsDiscrete.map_eq_bind, IsDiscrete.map_eq_bind,
    IsDiscrete.map_eq_bind, IsDiscrete.bind_bind]
  simp_rw [IsDiscrete.dirac_bind]

end Recolour

section Binomial

/-- `Bin(n, p)` is the number of successes in `n` independent trials. -/
theorem binomial_eq_map_count_iidList (n : ℕ) (p : I) :
    Bin(n, p) = (iidList Ber(true, false, p) n).map (List.count true) := by
  induction n with
  | zero => simp [iidList_zero, binomial_zero, IsDiscrete.map_eq_bind, IsDiscrete.dirac_bind]
  | succ n ih =>
    rw [binomial_succ, ih, iidList_succ]
    rand_norm
    congr! 4 with a l
    cases a <;> simp [add_comm]

/-- The number of draws equal to `i` is binomial. -/
theorem map_multinomial_eval (μ : Measure α) [μ.IsDiscrete] [IsProbabilityMeasure μ] (n : ℕ)
    (i : α) : (multinomial μ n).map (· i) = Bin(n, ⟨μ.real {i}, by simp⟩) := by
  classical
  have hμ : Ber(true, false, ⟨μ.real {i}, by simp⟩) = μ.map fun a ↦ decide (a = i) := by
    have hd : Measurable fun a ↦ decide (a = i) := measurable_to_bool (by
      convert measurableSet_singleton i using 1
      ext a
      simp)
    refine ext_of_measureReal_singleton fun b ↦ ?_
    rw [map_measureReal_apply hd (.singleton b)]
    cases b
    · rw [show (fun a ↦ decide (a = i)) ⁻¹' {false} = {i}ᶜ by ext; simp,
        probReal_compl_eq_one_sub (.singleton i)]
      simp
    · rw [show (fun a ↦ decide (a = i)) ⁻¹' {true} = {i} by ext; simp]
      simp
  have h (l : List α) : (l.map fun a ↦ decide (a = i)).count true = l.count i := by
    rw [List.count, List.countP_map, List.count]
    exact List.countP_congr fun a _ ↦ by simp
  rw [binomial_eq_map_count_iidList, hμ, ← map_iidList, multinomial_eq_map,
    map_map (measurable_pi_apply i) (by fun_prop), IsDiscrete.map_eq_bind, IsDiscrete.map_eq_bind,
    IsDiscrete.map_eq_bind, IsDiscrete.bind_bind]
  simp_rw [IsDiscrete.dirac_bind, h]
  rfl

end Binomial

section Mass

variable (μ : Measure α) [SFinite μ]

lemma multinomial_zero (μ : Measure α) : multinomial μ 0 = dirac 0 := by
  rw [multinomial, iidList_zero, IsDiscrete.dirac_bind]
  rfl

lemma multinomial_succ [Countable α] [DecidableEq α] (n : ℕ) :
    multinomial μ (n + 1) =
      μ.bind fun a ↦ (multinomial μ n).map fun m ↦ m + Pi.single a 1 := by
  rw [multinomial_eq_map, multinomial_eq_map, iidList_succ]
  rand_norm
  refine congrArg _ (funext fun a ↦ congrArg _ (funext fun l ↦ congrArg _ (funext fun b ↦ ?_)))
  by_cases h : a = b
  · subst h
    simp
  · simp [h, List.count_cons_of_ne h]

private lemma prod_factorial_mul_multinomial_apply [Fintype α] (n : ℕ) (m : α → ℕ)
    (hm : ∑ a, m a = n) :
    (∏ a, (m a).factorial : ℕ) * multinomial μ n {m} = n.factorial * ∏ a, μ {a} ^ m a := by
  classical
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := funext fun a ↦ by simpa using (Finset.sum_eq_zero_iff.1 hm) a
    simp [multinomial_zero]
  | succ n ih =>
    have key (a : α) : ((∏ b, (m b).factorial : ℕ) : ℝ≥0∞) *
        (μ {a} * ((multinomial μ n).map fun m' ↦ m' + Pi.single a 1) {m}) =
          m a * (n.factorial * ∏ b, μ {b} ^ m b) := by
      rw [map_apply (by fun_prop) (.singleton m)]
      rcases hj : m a with _ | j
      · have : (fun m' : α → ℕ ↦ m' + Pi.single a 1) ⁻¹' {m} = ∅ := by
          ext m'
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro rfl
          simp at hj
        simp [this]
      · set m' := Function.update m a j with hm'
        have ha : m' a = j := Function.update_self _ _ _
        have hne (b : α) (hb : b ∈ Finset.univ.erase a) : m' b = m b :=
          Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
        have hpre : (fun m' : α → ℕ ↦ m' + Pi.single a 1) ⁻¹' {m} = {m'} := by
          ext m''
          simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
          refine forall_congr' fun b ↦ ?_
          by_cases hb : b = a
          · subst hb
            simp [hj, ha]
          · simp [hb, hm']
        have hsum : ∑ b, m' b = n := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hj] at hm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha, Finset.sum_congr rfl hne]
          lia
        have hf : ∏ b, (m b).factorial = (j + 1) * ∏ b, (m' b).factorial := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ (fun b ↦ (m' b).factorial) (Finset.mem_univ a), hj, ha,
            Finset.prod_congr rfl fun b hb ↦ by rw [← hne b hb], Nat.factorial_succ, mul_assoc]
        have hp : ∏ b, μ {b} ^ m b = μ {a} * ∏ b, μ {b} ^ m' b := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ (fun b ↦ μ {b} ^ m' b) (Finset.mem_univ a), hj, ha,
            Finset.prod_congr rfl fun b hb ↦ by rw [← hne b hb], pow_succ', mul_assoc]
        rw [hpre, hf, hp, Nat.cast_mul, mul_left_comm (n.factorial : ℝ≥0∞), ← ih m' hsum]
        ring
    rw [multinomial_succ, IsDiscrete.bind_apply_eq_tsum _ _ (.singleton m), tsum_fintype,
      Finset.mul_sum, Finset.sum_congr rfl fun a _ ↦ key a, ← Finset.sum_mul, ← Nat.cast_sum, hm,
      Nat.factorial_succ, Nat.cast_mul, mul_assoc]

/-- The masses of the multinomial distribution. -/
theorem multinomial_apply_singleton [Fintype α] (m : α → ℕ) :
    multinomial μ (∑ a, m a) {m} =
      Nat.multinomial Finset.univ m * ∏ a, μ {a} ^ m a := by
  have h := prod_factorial_mul_multinomial_apply μ _ m rfl
  have h0 : ((∏ a, (m a).factorial : ℕ) : ℝ≥0∞) ≠ 0 := by
    simp [Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]
  rw [← ENNReal.mul_right_inj h0 (ENNReal.natCast_ne_top _), h, ← mul_assoc, ← Nat.cast_mul,
    Nat.multinomial_spec]

end Mass

end ProbabilityTheory
