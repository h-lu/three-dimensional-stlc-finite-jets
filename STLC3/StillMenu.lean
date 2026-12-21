/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeakConflict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System System.Cut Motion Motion.Profile Tame
variable {m : ℕ} {v : Input m} {X : System m} {Z : Axis} {μ t : ℝ}
  {x y : State} {R M : Move} {k : ℕ}

namespace Motion.Profile

def steady : Formula ℝ Unit where
  box := {0}
  compact := isCompact_singleton
  tame := Func.id.eq (Func.const 0)
  nonempty := singleton_nonempty _
  left := fun _ _ => 1
  right := fun _ _ => 0
  regular := fun _ _ => ⟨fun _ _ => analyticAt_const,fun _ _ => analyticAt_const⟩

lemma fixed (hv : InCube v) : ∀ _ : Unit, InCube v := fun _ => hv

lemma steady_move (hv : InCube v) (X : System m) (t : ℝ) (x : State) :
    move (v := fun _ => v) (fixed hv) X steady.left steady.right 0 0 t x =
      X.evolve hv t x := by
  have he : Motion.driver (v := fun _ => v) (fixed hv)
      (free steady.left steady.right 0 0 t) = t • (Signal.constant _ hv).driver := by
    apply ContinuousLinearMap.ext
    intro p
    rw [driver_sum,Fintype.sum_unique,smul_apply,← map_smul]
    congr 1
    ext s : 1
    rw [ContinuousMap.smul_apply',ContinuousMap.smul_apply]
    congr 1
    simp only [free,zero_smul,add_zero,Pi.smul_apply,ContinuousMap.smul_apply,
      square_value (steady.regular 0 rfl).1]
    simp [steady]
  unfold move endpoint path System.evolve System.endpoint
  rw [he]

lemma steady_test (hv : InCube v) (X : System m) (ht : 0 ≤ t) (x : State) :
    steady.test (v := fun _ => v) (fixed hv) X (t,x,X.evolve hv t x) := by
  refine ⟨0,rfl,0,by simp,t,⟨ht,le_rfl⟩,?_⟩
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul]
  exact steady_move hv X t x

lemma steady_menu (hv : InCube v) (hz : X.velocity v 0 = 0) (Z : Axis) (μ : ℝ) :
    Pieces X Z μ (steady.test (v := fun _ => v) (fixed hv) X) :=
  .profile steady _ (fun _ => Or.inl hz)

end Motion.Profile
end STLC3
