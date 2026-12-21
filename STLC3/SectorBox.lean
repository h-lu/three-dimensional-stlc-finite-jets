/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}


/-- The first differentials are normalized on a common section.
This fixes the relative scales of all transverse coordinates. -/
structure Box (U : Direction F X) (a : FastLabel F X) where
  D : Channel F X a
  straight : D.Straight
  longitudinal : ∀ q, fderiv ℝ D.Y.T 0 q = U.line q / U.line (X.vertex a 0)
  transverse : fderiv ℝ D.Y.A 0 (F.horizontal U.W) = 1

namespace Box
open CutField System.Cut

theorem exists_of (ho : F.Oriented X) (hX : X.drift 0 = 0) (U : Direction F X)
    (a : FastLabel F X) : Nonempty (Box U a) := by
  obtain ⟨A⟩ := Anchor.exists_of_fast (U.apart a) (ho.fields hX a)
  obtain ⟨H⟩ := transit_exists (X := X) (i := a) (L := U.line) (U.line_ne a)
  let L := fderiv ℝ (elapsed H) 0
  have hL : L (F.point 0 1) = 0 := elapsed_flat H (by simp [Direction.line,Crossing.line])
  have hE : L (X.vertex a 0) = 1 := (elapsed_rate H).self_of_nhds
  obtain ⟨B,hB⟩ := A.channel hL (by rw [hE]; exact one_pos)
  let Y : Coordinates :=
    ⟨elapsed H,A.T,A.Z,⟨elapsed_zero H,A.time₀,A.height₀⟩,elapsed_an H,A.time,A.height⟩
  have hd : HasFDerivAt Y.read B.L.toContinuousLinearMap 0 := by
    have he : B.L.toContinuousLinearMap =
        L.prod ((dual F (X.vertex a 0) (F.horizontal U.W)).prod F.Z) := by
      have hu := B.inv.forward
      rw [hB] at hu
      exact hu.unique (L.hasFDerivAt.prodMk (A.dt.prodMk A.dz))
    rw [he]
    exact (elapsed_an H).differentiableAt.hasFDerivAt.prodMk (A.dt.prodMk A.dz)
  obtain ⟨I,hI⟩ := Coordinates.inverse hd
  refine ⟨⟨⟨Y,I,B.L,hI,B.up,A.dz,zero_lt_one.trans_eq hE.symm,A.hold_t,A.hold_z⟩,
    elapsed_rate H,?_,?_⟩⟩
  · intro q
    let r := U.line q / U.line (X.vertex a 0)
    have hf : L (q - r • X.vertex a 0) = 0 :=
      elapsed_flat H (by dsimp only [r]; rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (U.line_ne a),sub_self])
    rw [map_sub,map_smul,smul_eq_mul,hE,mul_one] at hf
    exact sub_eq_zero.mp hf
  change fderiv ℝ A.T 0 _ = _
  rw [A.dt.fderiv,dual_unit (U.apart a)]

variable (D : Box U a)

lemma moving (b : FastLabel F X) : rate X b D.D.Y.T 0 ≠ 0 := by
  rw [MonotoneChart.rate,D.longitudinal]
  exact div_ne_zero (U.line_ne _) (U.line_ne _)

lemma first : Level F D.D.Y.T := by
  refine ⟨D.D.Y.time,D.D.Y.base.1,?_⟩
  rw [D.longitudinal]
  simp [Direction.line,Crossing.line]

lemma second : Level F D.D.Y.A := by
  refine ⟨D.D.Y.axis,D.D.Y.base.2.1,?_⟩
  exact congrArg (fun x : Space => x.2.1) ((D.D.matrix _).symm.trans D.D.up)

lemma unit : row F D.D.Y.A U.W = 1 := D.transverse

end Box
end FastSector
end STLC3
