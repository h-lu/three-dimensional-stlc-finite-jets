/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.CommonSolution

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

def sectionAt (Y : α × β → Track) (i : α) (r : β) := Y (i,r)

structure VPath (V : Ultrafilter β) (T : β → Track) (v : β × ℝ → ℝ) : Prop where
  packed : Pack V v
  start : ∀ᶠ i in V, v (i,0) = 0
  solves : ∀ᶠ z in box V ℝ, HasDerivAt (fun t => v (z.1,t)) ((T z.1).rhs (z.2,v z)) z.2

namespace Joint
variable (J : Joint U V Y) (h : ∀ᶠ i in U, Strip V (sectionAt Y i))
include J h


lemma equation : CommonForm U V (eval Y Track.rhs) := by
  have ht := (CommonForm.scalar U V Pair (fun j => (Y j).F)).mul
    (CommonForm.of_bulk (bulk (pack_fst (tower U V) ℝ ℝ)))
  have hv : CommonForm U V (fun z : (α × β) × Pair => z.2.2) :=
    CommonForm.of_bulk (bulk (pack_snd _ ℝ ℝ))
  have hs : SmallArg U V (fun z : (α × β) × Pair => (Y z.1).F * z.2.1) := by
    apply SmallArg.of_pack _ (Eventually.of_forall fun _ => by simp)
    filter_upwards [h] with i hi
    obtain ⟨_,_,hb⟩ := hi.F_bound
    exact (pack_scalar Pair (a := fun j => (Y (i,j)).F) hb).mul (pack_fst V ℝ ℝ)
  have hg : SmallArg U V (fun z : (α × β) × Pair => z.2.2) :=
    SmallArg.of_pack (Eventually.of_forall fun _ => pack_snd V ℝ ℝ)
      (Eventually.of_forall fun _ => rfl)
  exact (CommonForm.scalar U V Pair (fun j => (Y j).weight)).mul
    ((CommonForm.scalar U V Pair (fun j => (Y j).F)).mul
      ((J.rate.comp_pair ht hv hs hg).sub (J.base.dot.comp ht hs)))

theorem solve :
    ∃ v : (α × β) × ℝ → ℝ, CommonForm U V v ∧ SmallArg U V v ∧
      ∀ᶠ i in U, VPath V (sectionAt Y i) (fibre v i) := by
  have hb : CurveBound U V (eval Y Track.rhs) := h.mono fun _ hi => hi.rhs_bound
  obtain ⟨v,hv,hs,hp,he⟩ := (J.equation h).solution hb
  refine ⟨v,hv,hs,?_⟩
  unfold OnCurves at he
  filter_upwards [hp,tower_iff.mp hs.2,he] with i hi hz hd
  exact ⟨hi,hz,hd⟩

end Joint
end Comparison
end STLC3
