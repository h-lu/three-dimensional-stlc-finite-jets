/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}


def invert : Space ≃L[ℝ] Space :=
  (ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ)))

lemma invert_apply (w : Space) : invert w = (-w.1,w.2.1,-w.2.2) := rfl

lemma invert_twice (w : Space) : invert (invert w) = w := by
  simp [invert_apply]

def returnChart : Coordinates where
  T := -D.Y.T
  A := D.Y.A
  Z := -D.Y.Z
  base := by simp [D.Y.base.1,D.Y.base.2.1,D.Y.base.2.2]
  time := D.Y.time.neg
  axis := D.Y.axis
  height := D.Y.height.neg

lemma return_inverse : Inverse D.returnChart (D.I ∘ invert) (D.L.trans invert) := by
  refine ⟨?_,D.inv.regular.comp_of_eq (invert.analyticAt _) (map_zero _),
    D.inv.tame.comp (Func.linear invert.toContinuousLinearMap),
    by simp [D.inv.zero],?_,?_⟩
  · exact (invert.hasFDerivAt).comp 0 D.inv.forward
  · have ht := invert.continuous.tendsto 0
    rw [map_zero] at ht
    filter_upwards [ht.eventually D.inv.hit] with w he
    exact (congrArg invert he).trans (invert_twice w)
  filter_upwards [D.inv.reverse] with q he
  change D.I (invert (invert (D.Y.read q))) = q
  rw [invert_twice,he]

def reverse : Channel F.flip X.opposite i where
  Y := D.returnChart
  I := D.I ∘ invert
  L := D.L.trans invert
  inv := D.return_inverse
  up := by
    have hh : F.flip.point 0 1 = -F.point 0 1 := by
      rw [Frame.flip_point,Frame.point,Frame.point,show ((0,-1):Plane × ℝ) = -(0,1) by simp]
      exact map_neg _ _
    rw [hh,map_neg,ContinuousLinearEquiv.trans_apply,D.up]
    simp [invert_apply]
  height := D.height.neg
  fast := by
    change 0 < fderiv ℝ (-D.Y.T) 0 (X.opposite.vertex i 0)
    rw [fderiv_neg,System.opposite_vertex,map_neg,neg_apply,neg_neg]
    exact D.fast
  axis := by
    filter_upwards [D.axis.reverse] with p hp using neg_injective hp
  level := D.level.reverse

lemma reversed_rates (v : Input m) (w : Space) :
    D.reverse.longitudinal v w = D.longitudinal v (invert w) ∧
    D.reverse.across v w = -D.across v (invert w) ∧
    D.reverse.climb v w = D.climb v (invert w) := by
  simp only [longitudinal,across,climb,axial,transverse,vertical,component,
    reverse,returnChart,Function.comp_apply,System.opposite_velocity,fderiv_neg,map_neg,
    neg_apply,neg_neg,and_self]

lemma reversed_target (A H : ℝ → ℝ) (t : ℝ) :
    D.reverse.target (-A) (-H) t = D.target A H t := by
  simp [target,reverse,invert_apply,Singular.height]

end Channel
end MonotoneChart
end STLC3
