/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame
open Turn Scale Tame.Preparation MonotoneChart
variable (F : Frame) {x y z : State} {p q : ℝ} {u v : ℝ → State} {a b : Value tiny}


def layout : Space ≃L[ℝ] Plane × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (Channel.screen x,x.2.2)
      invFun := fun x => (x.1 0,x.1 1,x.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      left_inv := by rintro ⟨x,y,z⟩; simp [Channel.screen_eq,basis]
      right_inv := by
        rintro ⟨x,z⟩
        exact Prod.ext (basis_decomp x).symm rfl }

def X₁ : Axis := Transport.coord F 0
def Y₁ : Axis := Transport.coord F 1
def ex := F.point (basis 0) 0
def ey := F.point (basis 1) 0
def ez := F.point 0 1

lemma first_coord (x : State) : F.X₁ x = F.P x 0 := rfl
lemma second_coord (x : State) : F.Y₁ x = F.P x 1 := rfl

@[simp] lemma xx : F.X₁ F.ex = 1 := by simp [first_coord,ex,basis]
@[simp] lemma xy : F.X₁ F.ey = 0 := by simp [first_coord,ey,basis]
@[simp] lemma xz : F.X₁ F.ez = 0 := by simp [first_coord,ez]
@[simp] lemma yx : F.Y₁ F.ex = 0 := by simp [second_coord,ex,basis]
@[simp] lemma yy : F.Y₁ F.ey = 1 := by simp [second_coord,ey,basis]
@[simp] lemma yz : F.Y₁ F.ez = 0 := by simp [second_coord,ez]
@[simp] lemma zx : F.Z F.ex = 0 := by simp [ex]
@[simp] lemma zy : F.Z F.ey = 0 := by simp [ey]
@[simp] lemma zz : F.Z F.ez = 1 := by simp [ez]

lemma expand (x : State) : F.X₁ x • F.ex + F.Y₁ x • F.ey + F.Z x • F.ez = x := by
  apply F.injective
  simp only [ex,ey,ez,point,map_add,map_smul,F.apply_symm_apply]
  exact Prod.ext (by simp [first_coord,second_coord,← basis_decomp]; rfl)
    (by simp; rfl)

lemma by_coords (hx : F.X₁ x = F.X₁ y) (hy : F.Y₁ x = F.Y₁ y)
    (hz : F.Z x = F.Z y) : x = y := by
  exact (F.expand x).symm.trans (by rw [hx,hy,hz,F.expand])

lemma det_eq (x y : State) : Transport.area F x y =
    F.X₁ x * F.Y₁ y - F.Y₁ x * F.X₁ y := rfl

lemma row_eq (x : State) (L : Axis) :
    L x = F.X₁ x * L F.ex + F.Y₁ x * L F.ey + F.Z x * L F.ez := by
  simpa only [map_add,map_smul,smul_eq_mul] using (congrArg L (F.expand x)).symm

end Frame
end STLC3
