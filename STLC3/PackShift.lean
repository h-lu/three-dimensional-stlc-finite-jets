/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RelatedFields
public import STLC3.PackSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

variable {r w : α × V × E → E} {U Z : α × E → E}

/-- Scaled time variables are independent of the initial state. -/
structure Shift (u : Ultrafilter α) (r : α × V × E → E) : Prop where
  pack : Pack u r
  initial : ∀ᶠ z in box u E, r (z.1,0,z.2) = z.2

namespace Shift
variable (hr : Shift u r)
include hr

lemma small : Tendsto r (box u (V × E)) (𝓝 0) :=
  pack_input hr.pack ((box_zero u E).eventually hr.initial)

lemma differential : ∀ᶠ z in box u E, spatial r (z.1,0,z.2) = 1 := by
  filter_upwards [box_local hr.initial] with z hz
  exact ((hasFDerivAt_id z.2).congr_of_eventuallyEq hz).fderiv

variable [CompleteSpace E]

lemma near_id : Tendsto (spatial r) (box u (V × E)) (𝓝 1) :=
  pack_limit (pack_spatial hr.pack)
    (tendsto_const_nhds.congr' (EventuallyEq.symm ((box_zero u E).eventually hr.differential)))

lemma units : ∀ᶠ z in box u (V × E), IsUnit (spatial r z) :=
  hr.near_id.eventually (IsOpen.mem_nhds Units.isOpen isUnit_one)

omit hr in
def pull (r : α × V × E → E) (U : α × E → E) (z : α × V × E) :=
  Ring.inverse (spatial r z) (U (z.1,r z))

lemma pull_pack (hU : Pack u U) : Pack u (pull r U) :=
  pack_apply (pack_inv_clm (pack_spatial hr.pack) hr.near_id) (pack_comp hU hr.pack hr.small)

omit [CompleteSpace E] in
lemma pull_zero (U : α × E → E) :
    ∀ᶠ z in box u E, pull r U (z.1,0,z.2) = U z := by
  filter_upwards [hr.differential,hr.initial] with z hd hi
  rw [pull,hd,Ring.inverse_one,one_apply_eq_self,hi]

lemma pull_relates (U : α × E → E) :
    ∀ᶠ z in box u (V × E), Relates (fun x => r (z.1,z.2.1,x)) z.2.2
      (fun x => pull r U (z.1,z.2.1,x)) (fun x => U (z.1,x)) := by
  filter_upwards [pack_analytic hr.pack,box_slice hr.units] with z ha hu
  refine ⟨ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_⟩
  filter_upwards [hu] with x hx
  change spatial r (z.1,z.2.1,x) (Ring.inverse (spatial r (z.1,z.2.1,x)) _) = _
  rw [← mul_apply_eq_comp,Ring.mul_inverse_cancel _ hx,
    one_apply_eq_self]

end Shift

end Tame.Preparation
end STLC3
