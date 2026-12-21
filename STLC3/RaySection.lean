/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectGap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

/-- Coordinates in the horizontal plane. The cut direction has
coordinates (a,1), so the transverse coordinate is x₀−a y₀. -/
def planar : Plane ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Plane,Module.finrank_prod])

def direction (a : ℝ) : Plane := planar.symm (a,1)

lemma direction_ne (a : ℝ) : direction a ≠ 0 := by
  intro h
  have he := congrArg (fun z => (planar z).2) h
  simp [direction] at he

namespace Cut

variable (F) (a)

def X₀ : Axis :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (planar.toContinuousLinearMap.comp F.P)

def Y : Axis :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (planar.toContinuousLinearMap.comp F.P)

def T : Axis := X₀ F - a • Y F

def point (p : ℝ × ℝ) := F.point (p.1 • direction a) p.2
def coord (q : State) := (Y F q,F.Z q)

def includeRay : (ℝ × ℝ) →L[ℝ] State :=
  F.symm.toContinuousLinearMap.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    (direction a)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

def project : State →L[ℝ] ℝ × ℝ := (Y F).prod F.Z

lemma include_eq (u : ℝ × ℝ) : includeRay F a u = point F a u := rfl

lemma project_eq (q : State) : project F q = coord F q := rfl

lemma transverse (q : State) : T F a q = X₀ F q-a*Y F q := rfl

@[simp] lemma point_zero : point F a 0 = 0 := (includeRay F a).map_zero

@[simp] lemma point_T (u : ℝ × ℝ) : T F a (point F a u) = 0 := by
  change (planar (F.P _)).1-a*(planar (F.P _)).2 = 0
  simp [point,direction,mul_comm]

@[simp] lemma point_Y (u : ℝ × ℝ) : Y F (point F a u) = u.1 := by
  change (planar (F.P _)).2 = _
  simp [point,direction]

@[simp] lemma point_Z (u : ℝ × ℝ) : F.Z (point F a u) = u.2 := F.Z_point _ _

@[simp] lemma project_point (u : ℝ × ℝ) : project F (point F a u) = u := by
  simp [project_eq,coord]

variable {F a}

lemma horizontal_iff : T F a v = 0 ↔ F.P v = Y F v • direction a := by
  have h : planar (F.P v) = (X₀ F v,Y F v) := rfl
  rw [← planar.injective.eq_iff,map_smul,h,direction,planar.apply_symm_apply,transverse,
    sub_eq_zero]
  simp [Prod.ext_iff,mul_comm]

lemma restore (h : T F a v = 0) : point F a (project F v) = v := by
  rw [project_eq,coord,point]
  simp only [← horizontal_iff.mp h,F.point_coord]

lemma eq_zero (h : T F a v = 0) (hy : Y F v = 0) (hz : F.Z v = 0) : v = 0 := by
  rw [← restore h,project_eq,coord,hy,hz]
  exact point_zero _ _

lemma move_x (hv : F.P v = b • direction a) : T F a v = 0 := by
  apply horizontal_iff.mpr
  have he : Y F v = b := by
    change (planar (F.P v)).2 = b
    rw [hv,map_smul,direction,planar.apply_symm_apply]
    simp
  rwa [he]

lemma point_analytic (F : Frame) (a : ℝ) : AnalyticAt ℝ (point F a) 0 :=
  (includeRay F a).analyticAt _

end Cut
end System
end STLC3
