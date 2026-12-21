/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
abbrev Projector := State →L[ℝ] Plane
abbrev EndPlane := Plane →L[ℝ] Plane
variable {F : Frame} {n : Axis} {L : Projector} {H : EndPlane}
    {x y : Plane} {u v : State} {s b : ℝ}

def basis (i : Fin 2) : Plane := EuclideanSpace.single i 1

lemma basis_decomp (x : Plane) : x = x 0 • basis 0 + x 1 • basis 1 := by
  ext i
  fin_cases i <;> simp [basis]

def jac (H : EndPlane) := det (H (basis 0)) (H (basis 1))

lemma apply_det (H : EndPlane) (x y : Plane) :
    det (H x) (H y) = jac H * det x y := by
  have hx : H x = x 0 • H (basis 0) + x 1 • H (basis 1) := by
    conv => lhs; arg 2; rw [basis_decomp x]
    rw [map_add,map_smul,map_smul]
  have hy : H y = y 0 • H (basis 0) + y 1 • H (basis 1) := by
    conv => lhs; arg 2; rw [basis_decomp y]
    rw [map_add,map_smul,map_smul]
  rw [hx,hy]
  simp only [jac,det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma det_add (x y z : Plane) : det x (y+z) = det x y + det x z := by
  simp only [det,PiLp.add_apply]
  ring

lemma det_sum (x y z : Plane) (s t : ℝ) :
    det (x + s • z) (y + t • z) = det x y + t * det x z + s * det z y := by
  simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

def sectionMap (F : Frame) (n : Axis) : Plane →L[ℝ] State :=
  F.horizontal - F.vertical.comp (n.comp F.horizontal)

def restrict (F : Frame) (n : Axis) (L : Projector) : EndPlane :=
  L.comp (sectionMap F n)

lemma section_apply (F : Frame) (n : Axis) (x : Plane) :
    sectionMap F n x = F.horizontal x - n (F.horizontal x) • F.point 0 1 := by
  rw [sectionMap,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← F.vertical_apply,← map_smul,smul_eq_mul,mul_one]

lemma project_decomp (hn : n (F.point 0 1) = 1) (L : Projector) (u : State) :
    L u = restrict F n L (F.P u) + n u • L (F.point 0 1) := by
  have hm : F.horizontal (F.P u) + F.Z u • F.point 0 1 = u := by
    rw [← F.vertical_apply,← map_smul,smul_eq_mul,mul_one,F.coord_add]
  have hh := congrArg n hm
  rw [map_add,map_smul,hn,smul_eq_mul,mul_one] at hh
  rw [restrict,ContinuousLinearMap.comp_apply,section_apply,← map_smul,← map_add,← hh,add_smul]
  congr 1
  rw [← add_assoc,sub_add_cancel,hm]

lemma project_det (hn : n (F.point 0 1) = 1) (L : Projector) (u v : State) :
    det (L u) (L v) = jac (restrict F n L) * det (F.P u) (F.P v)
      + n v * det (restrict F n L (F.P u)) (L (F.point 0 1))
      + n u * det (L (F.point 0 1)) (restrict F n L (F.P v)) := by
  rw [project_decomp hn L u,project_decomp hn L v,det_sum,apply_det]

lemma restrict_eq (hz : L (F.point 0 1) = 0) (n : Axis) :
    restrict F n L = L.comp F.horizontal := by
  ext x
  simp [restrict,section_apply,map_sub,map_smul,hz]

end Turn
end STLC3
