/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.DiscreteMeasure.Monad
public meta import Lean.Elab.Do

/-!
# `do`-notation for measures

`do_rand` is `do`-notation for `Measure`: `return a` is `Measure.dirac a`, and `let x ← μ; κ x` is
`μ.bind κ`. There is no `Monad` instance, since `Measure α` depends on `[MeasurableSpace α]`.
It is only notation, so all lemmas on `Measure.bind` apply.

For discrete measures, the monad laws hold for arbitrary functions and kernels
(see `Mathlib/MeasureTheory/Measure/DiscreteMeasure/Monad.lean`). The tactic `rand_norm` uses them
to normalise `do_rand`-blocks.

## Main statements

* `Measure.IsDiscrete.bind_comm`: two independent draws can be swapped.
* `Measure.IsDiscrete.map_bind`, `Measure.IsDiscrete.bind_map`: `map` and `bind`.
* `Measure.IsDiscrete.bind_apply_eq_tsum`: the masses of `μ.bind f`.
-/

public meta section Notation

open Lean Lean.Parser.Term Lean.Elab Lean.Elab.Do

/-- The operations for `do_rand`: `pure` is `Measure.dirac`, and `bind` is `Measure.bind`. -/
def MeasureTheory.Measure.randOps : DoOps := { DoOps.default with
  mkPureApp _ e := do
    let eStx ← Term.exprToSyntax e
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.dirac $eStx)) none
  mkBindApp _ _ e k := do
    let eStx ← Term.exprToSyntax e
    let kStx ← Term.exprToSyntax k
    Term.elabTermEnsuringType (← `(MeasureTheory.Measure.bind $eStx $kStx)) none
  isPureApp? e :=
    if e.isAppOfArity ``MeasureTheory.Measure.dirac 3 then some e.appArg! else none
  splitMonadApp? type := do
    let type ← Meta.whnfR type.consumeMData
    unless type.isAppOfArity ``MeasureTheory.Measure 2 do return none
    let resultType := type.getAppArgs[0]!
    let u ← Meta.getDecLevel resultType
    return some ({ m := type.getAppFn, u := u.normalize, v := u.normalize }, resultType)
  mkMonadApp α := do
    let m ← Term.exprToSyntax (← read).monadInfo.m
    Term.elabTermEnsuringType (← `($m $(← Term.exprToSyntax α))) none }

/-- `do_rand` is `do`-notation for `Measure`: `return a` is `Measure.dirac a`, and
`let x ← μ; κ x` is `μ.bind κ`. -/
syntax (name := doRand) "do_rand " doSeq : term

/-- Elaborator for `do_rand`. -/
@[term_elab doRand] def elabDoRand : Term.TermElab := fun stx et? => do
  let `(do_rand $doSeq) := stx | throwUnsupportedSyntax
  elabDoWith MeasureTheory.Measure.randOps doSeq et?

end Notation

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- An experiment whose result is not used can be left out. -/
lemma bind_const_of_isProbabilityMeasure (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) :
    μ.bind (fun _ ↦ ν) = ν := by
  simp [bind_const]

namespace IsDiscrete

variable (μ : Measure α) [μ.IsDiscrete] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

lemma map_eq_bind (g : α → β) : μ.map g = μ.bind fun a ↦ dirac (g a) :=
  (bind_dirac_eq_map μ g).symm

lemma map_bind (f : α → Measure β) [∀ a, (f a).IsDiscrete] [∀ a, SFinite (f a)]
    [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))] (g : β → γ) :
    (μ.bind f).map g = μ.bind fun a ↦ (f a).map g := by
  simp_rw [map_eq_bind, bind_bind]

lemma bind_map [MeasurableSingletonClass β] (g : α → β) (f : β → Measure γ) :
    (μ.map g).bind f = μ.bind fun a ↦ f (g a) := by
  simp_rw [map_eq_bind, bind_bind, dirac_bind]

lemma bind_apply_eq_tsum (f : α → Measure β) {s : Set β} (hs : MeasurableSet s) :
    μ.bind f s = ∑' a, μ {a} * f a s := by
  rw [bind_apply hs (IsDiscrete.aemeasurable μ _), lintegral_eq_tsum]

/-- Two independent draws can be swapped. -/
lemma bind_comm (ν : Measure β) [ν.IsDiscrete] [SFinite ν]
    [MeasurableSingletonClass (NullMeasurableSpace β ν)] (f : α → β → Measure γ) :
    (μ.bind fun a ↦ ν.bind (f a)) = ν.bind fun b ↦ μ.bind fun a ↦ f a b := by
  ext s hs
  simp_rw [bind_apply_eq_tsum _ _ hs, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b ↦ tsum_congr fun a ↦ by ring

end IsDiscrete

end MeasureTheory.Measure

/-- Normalise `do_rand`-blocks by the monad laws for discrete measures: `map` is written as `bind`,
`bind`s are associated to the right, and draws from `dirac a` are replaced by `a`. -/
macro (name := randNorm) "rand_norm" : tactic =>
  `(tactic| simp only [MeasureTheory.Measure.IsDiscrete.map_eq_bind,
    MeasureTheory.Measure.IsDiscrete.bind_bind, MeasureTheory.Measure.IsDiscrete.dirac_bind,
    MeasureTheory.Measure.bind_dirac])

end
