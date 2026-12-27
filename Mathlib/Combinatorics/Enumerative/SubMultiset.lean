/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting sub-multisets

## Main statements

* `Multiset.card_filter_powersetCard_count_eq`: the number of sub-multisets of `s` which contain
  each `i` exactly `m i` times is `∏ i, (s.count i).choose (m i)`.
* `Multiset.bind_map_cons_powersetCard_erase`: taking an element `a` of `s`, and then `n` elements
  of `s.erase a`, gives every sub-multiset of size `n + 1` exactly `n + 1` times.
-/

public section

namespace Multiset

variable {ι : Type*} [DecidableEq ι]

/-- The number of sub-multisets of `s` which contain each `i` exactly `m i` times. -/
theorem card_filter_powersetCard_count_eq [Fintype ι] (s : Multiset ι) :
    ∀ m : ι → ℕ, ((s.powersetCard (∑ i, m i)).filter fun t ↦ ∀ i, t.count i = m i).card =
      ∏ i, (s.count i).choose (m i) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro m
    by_cases h : ∀ i, m i = 0
    · simp [h, Multiset.filter_singleton]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hs : ∑ i, m i ≠ 0 := fun h0 ↦ hi (by simpa using (Finset.sum_eq_zero_iff.1 h0) i)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
      rw [hk, Multiset.powersetCard_zero_right, Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp
      · simpa using Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)
  | cons a s ih =>
    intro m
    have hr (m' : ι → ℕ) (h : ∀ i ≠ a, m' i = m i) :
        ∏ i ∈ Finset.univ.erase a, (s.count i).choose (m' i) =
          ∏ i ∈ Finset.univ.erase a, ((a ::ₘ s).count i).choose (m i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [h i (Finset.ne_of_mem_erase hi), Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hi)]
    rcases hn : m a with _ | j
    · rcases hk : ∑ i, m i with _ | k
      · have h0 (i : ι) : m i = 0 := by simpa using (Finset.sum_eq_zero_iff.1 hk) i
        simp [h0, Multiset.filter_singleton]
      · rw [Multiset.powersetCard_cons, Multiset.filter_add, Multiset.card_add, ← hk, ih m,
          Multiset.filter_eq_nil.2, Multiset.card_zero, add_zero,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ (fun i ↦ ((a ::ₘ s).count i).choose (m i)) (Finset.mem_univ a),
          hr m (fun _ _ ↦ rfl), hn]
        · simp
        · intro t ht h
          obtain ⟨t', -, rfl⟩ := Multiset.mem_map.1 ht
          have := h a
          rw [Multiset.count_cons_self, hn] at this
          omega
    · set m' := Function.update m a j with hm'
      have hsum : ∑ i, m i = ∑ i, m' i + 1 := by
        rw [← Finset.add_sum_erase _ m (Finset.mem_univ a),
          ← Finset.add_sum_erase _ m' (Finset.mem_univ a),
          Finset.sum_congr rfl fun i hi ↦
            show m' i = m i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
        rw [hn, show m' a = j from Function.update_self _ _ _]; exact Nat.add_right_comm _ _ _
      have key : ((s.powersetCard (∑ i, m' i)).map (a ::ₘ ·)).filter
            (fun t ↦ ∀ i, t.count i = m i) =
          ((s.powersetCard (∑ i, m' i)).filter fun t ↦ ∀ i, t.count i = m' i).map (a ::ₘ ·) := by
        rw [Multiset.filter_map]
        congr 1
        refine Multiset.filter_congr fun t _ ↦ forall_congr' fun i ↦ ?_
        by_cases hi : i = a
        · subst hi; simp [hm', hn]
        · simp [hm', hi, Multiset.count_cons_of_ne hi]
      have h1 := ih m
      rw [hsum] at h1
      rw [hsum, Multiset.powersetCard_cons, Multiset.filter_add, Multiset.card_add, h1, key,
        Multiset.card_map, ih m',
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ (fun i ↦ (s.count i).choose (m' i)) (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ (fun i ↦ ((a ::ₘ s).count i).choose (m i)) (Finset.mem_univ a),
        hr m (fun _ _ ↦ rfl), hr m' (fun i hi ↦ Function.update_of_ne hi _ _), ← add_mul]
      congr 1
      simp [hm', hn, Nat.choose_succ_succ, add_comm]

/-- Taking an element `a` of `s`, and then `n` elements of `s.erase a`, gives every sub-multiset of
size `n + 1` exactly `n + 1` times. -/
theorem bind_map_cons_powersetCard_erase (s : Multiset ι) (n : ℕ) :
    (s.bind fun a ↦ ((s.erase a).powersetCard n).map (a ::ₘ ·)) =
      (n + 1) • s.powersetCard (n + 1) := by
  induction s using Multiset.induction_on generalizing n with
  | empty => simp [powersetCard_zero_right]
  | cons a s ih =>
    rw [cons_bind, erase_cons_head]
    cases n with
    | zero => simp [powersetCard_one, bind_singleton, ← singleton_add, add_comm, one_nsmul]
    | succ n =>
      have h : (s.bind fun b ↦ (((a ::ₘ s).erase b).powersetCard (n + 1)).map (b ::ₘ ·)) =
          (s.bind fun b ↦ ((s.erase b).powersetCard (n + 1)).map (b ::ₘ ·)) +
            (s.bind fun b ↦ ((s.erase b).powersetCard n).map (b ::ₘ ·)).map (a ::ₘ ·) := by
        rw [map_bind, ← bind_add]
        refine bind_congr fun b hb ↦ ?_
        rw [erase_cons_tail_of_mem hb, powersetCard_cons, map_add]
        simp [Multiset.map_map, cons_swap a b]
      rw [h, ih, ih, powersetCard_cons (n + 1), map_nsmul, nsmul_add, add_left_comm,
        ← succ_nsmul']

end Multiset
