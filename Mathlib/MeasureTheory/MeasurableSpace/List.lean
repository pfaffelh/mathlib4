/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Measurable spaces of lists and multisets

A set of lists is measurable if, for every `n`, its lists of length `n` form a measurable set in the
product `Fin n → α`. So `List α` is the disjoint union of the products. A set of multisets is
measurable if the set of lists representing its elements is measurable.

## Main statements

* `List.measurable_iff`, `Multiset.measurable_iff`: a function on lists is measurable if and only
  if it is measurable on all products `Fin n → α`, and a function on multisets is measurable if and
  only if it is measurable as a function of lists.
* `List.measurable_cons`, `List.measurable_length`, `List.measurable_map`, `List.measurable_countP`,
  `List.measurable_count`: measurability of basic operations.
* `Multiset.measurable_countP`, `Multiset.measurable_count`: the number of points in a measurable
  set, and the multiplicity of a measurable point.
* If points in `α` are measurable, so are points in `List α` and `Multiset α`. If in addition `α`
  is countable, all sets of lists and of multisets are measurable.
-/

public section

open MeasureTheory Set

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace List

/-- A set of lists is measurable if, for every `n`, its lists of length `n` form a measurable set in
the product `Fin n → α`. -/
instance instMeasurableSpace : MeasurableSpace (List α) :=
  ⨅ n, MeasurableSpace.pi.map (List.ofFn (n := n))

lemma measurableSet_iff {S : Set (List α)} :
    MeasurableSet S ↔ ∀ n, MeasurableSet ((List.ofFn (n := n)) ⁻¹' S) := by
  rw [instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  rfl

@[fun_prop]
lemma measurable_ofFn (n : ℕ) : Measurable (List.ofFn (n := n) (α := α)) :=
  fun _ h ↦ measurableSet_iff.1 h n

lemma measurable_iff {f : List α → β} :
    Measurable f ↔ ∀ n, Measurable fun v : Fin n → α ↦ f (List.ofFn v) :=
  ⟨fun h n ↦ h.comp (measurable_ofFn n), fun h _ hs ↦ measurableSet_iff.2 fun n ↦ h n hs⟩

@[fun_prop]
lemma measurable_length : Measurable (List.length (α := α)) :=
  measurable_iff.2 fun n ↦ by simp

@[fun_prop]
lemma measurable_map {f : α → β} (hf : Measurable f) : Measurable (List.map f) :=
  measurable_iff.2 fun n ↦ by
    have : (fun v : Fin n → α ↦ List.map f (List.ofFn v)) = List.ofFn ∘ fun v i ↦ f (v i) := by
      ext1 v
      simp [List.map_ofFn, Function.comp_def]
    rw [this]
    fun_prop

@[fun_prop]
lemma measurable_countP {p : α → Bool} (hp : Measurable p) : Measurable (List.countP p) :=
  measurable_iff.2 fun n ↦ by
    have : (fun v : Fin n → α ↦ List.countP p (List.ofFn v)) =
        fun v ↦ ∑ i, (p (v i)).toNat := by
      ext1 v
      rw [← List.sum_ofFn]
      induction n with
      | zero => simp
      | succ n ih =>
        simp [List.ofFn_succ, List.countP_cons, ih, add_comm, Bool.toNat, Bool.cond_eq_ite]
    rw [this]
    fun_prop

@[fun_prop]
lemma measurable_count [DecidableEq α] [MeasurableSingletonClass α] (a : α) :
    Measurable (List.count a) :=
  measurable_countP (measurable_to_bool (by
    convert measurableSet_singleton a using 1
    ext b
    simp))

lemma measurableEmbedding_ofFn (n : ℕ) : MeasurableEmbedding (List.ofFn (n := n) (α := α)) where
  injective := List.ofFn_injective
  measurable := measurable_ofFn n
  measurableSet_image' s hs := measurableSet_iff.2 fun m ↦ by
    by_cases h : m = n
    · subst h
      rwa [preimage_image_eq _ List.ofFn_injective]
    · convert MeasurableSet.empty
      ext v
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨w, -, hw⟩
      exact h (by simpa using (congrArg List.length hw).symm)

lemma measurable_cons : Measurable fun q : α × List α ↦ q.1 :: q.2 := by
  intro S hS
  let g (n : ℕ) : α × (Fin n → α) → α × List α := Prod.map id List.ofFn
  have hg (n : ℕ) : MeasurableEmbedding (g n) :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_ofFn n)
  have hU : (fun q : α × List α ↦ q.1 :: q.2) ⁻¹' S = ⋃ n, g n ''
      ((fun q : α × (Fin n → α) ↦ List.ofFn (Fin.cons q.1 q.2 : Fin (n + 1) → α)) ⁻¹' S) := by
    ext ⟨a, l⟩
    simp only [mem_preimage, mem_iUnion, mem_image, Prod.exists]
    constructor
    · intro h
      exact ⟨l.length, a, l.get, by simpa [List.ofFn_succ] using h, by simp [g]⟩
    · rintro ⟨n, b, v, h, hb⟩
      simp only [g, Prod.map_apply, id_eq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simpa [List.ofFn_succ] using h
  rw [hU]
  refine .iUnion fun n ↦ (hg n).measurableSet_image.2 (((measurable_ofFn (n + 1)).comp ?_) hS)
  refine measurable_pi_iff.2 fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using measurable_fst
  | succ i =>
    simp only [Fin.cons_succ]
    fun_prop

instance instMeasurableSingletonClass [MeasurableSingletonClass α] :
    MeasurableSingletonClass (List α) :=
  ⟨fun _ ↦ measurableSet_iff.2 fun _ ↦
    (subsingleton_singleton.preimage List.ofFn_injective).measurableSet⟩

/-- For countable `α` with measurable points, all sets of lists are measurable. -/
instance instDiscreteMeasurableSpace [Countable α] [MeasurableSingletonClass α] :
    DiscreteMeasurableSpace (List α) :=
  ⟨fun _ ↦ measurableSet_iff.2 fun _ ↦ .of_discrete⟩

end List

namespace Multiset

/-- A set of multisets is measurable if the set of lists representing its elements is measurable. -/
instance instMeasurableSpace : MeasurableSpace (Multiset α) :=
  List.instMeasurableSpace.map Multiset.ofList

lemma measurableSet_iff {S : Set (Multiset α)} :
    MeasurableSet S ↔ MeasurableSet {l : List α | (l : Multiset α) ∈ S} := Iff.rfl

@[fun_prop]
lemma measurable_ofList : Measurable (Multiset.ofList (α := α)) := fun _ h ↦ h

lemma measurable_iff {f : Multiset α → β} :
    Measurable f ↔ Measurable fun l : List α ↦ f (Multiset.ofList l) :=
  ⟨fun h ↦ h.comp measurable_ofList, fun h _ hs ↦ h hs⟩

@[fun_prop]
lemma measurable_card : Measurable (Multiset.card (α := α)) :=
  measurable_iff.2 <| by simpa using List.measurable_length

@[fun_prop]
lemma measurable_map {f : α → β} (hf : Measurable f) : Measurable (Multiset.map f) :=
  measurable_iff.2 <| measurable_ofList.comp (List.measurable_map hf)

/-- The number of points in a measurable set is measurable. -/
lemma measurable_countP {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable (Multiset.countP p) :=
  measurable_iff.2 <| by
    simpa using List.measurable_countP (p := fun a ↦ decide (p a)) (measurable_to_bool (by
      convert hp using 1
      ext a
      simp))

@[fun_prop]
lemma measurable_count [DecidableEq α] [MeasurableSingletonClass α] (a : α) :
    Measurable (Multiset.count a) :=
  measurable_countP (by simp [eq_comm (a := a)])

instance instMeasurableSingletonClass [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Multiset α) := by
  refine ⟨fun s ↦ measurableSet_iff.2 ?_⟩
  induction s using Quotient.inductionOn with
  | h l =>
    refine (l.permutations.finite_toSet.subset fun l' h ↦ ?_).measurableSet
    simpa using h

/-- For countable `α` with measurable points, all sets of multisets are measurable. -/
instance instDiscreteMeasurableSpace [Countable α] [MeasurableSingletonClass α] :
    DiscreteMeasurableSpace (Multiset α) :=
  ⟨fun _ ↦ measurableSet_iff.2 .of_discrete⟩

end Multiset
