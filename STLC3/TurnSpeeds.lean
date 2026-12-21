/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CramerAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}


namespace Report
variable (h : S.Report P) (hv : P.Valid)
include h hv

lemma d_speed (hi : (i,true) ∈ P.roles) :
    C.d₀ i S*S.vx (C.vector i) ∼ₐ C.sign*S.x := by
  have hn : scalar tiny |C.U i| ≠ 0 := scalar_nonzero (hv.speed hi)
  have he : scalar tiny (C.U i) = scalar tiny |C.U i| * C.sign :=
    congrArg (scalar tiny) (hv.U_sign hi)
  have hx : S.vx (C.vector i) ∼ₐ scalar tiny (C.U i) :=
    (h.toBasic.value (C.u_an i)).trans (scalar_lower (mul_ne_zero_iff.mp (hv.radial _ hi).ne').2)
  have ht := hx.mul_left (C.d₀ i S)
  rwa [he,← mul_assoc,C.d_eq,div_mul_cancel₀ _ hn,mul_comm S.x] at ht

lemma d_drift (hi : (i,true) ∈ P.roles) (hz : C.d₀ i S*S.z ≪ₐ S.y) :
    C.d₀ i S*S.vy (C.vector i) ≪ₐ S.y := by
  apply ((h.toBasic.axis_bounds C hv.ready i).1.mul_left _).faint
  rw [mul_add,mul_add]
  exact (((hv.d_size hi S).1.mul_right _).faint (h.horizontal hi).2).mul_abs.add
    (((h.unit hv hi).bounded _).mul_abs.add hz.mul_abs)

lemma l_drift (hi : (i,false) ∈ P.roles) :
    C.l₀ i S*S.vx (C.vector i) ≪ₐ S.x := by
  by_cases hx : X.vertex i 0 = 0
  · exact ((h.unit hv hi).bounded _).trans (h.toBasic.vx_slow C hx)
  exact (hv.l_radial hi h hx).mul_bound (h.toBasic.vx_bound C _)

lemma l_speed (hi : (i,false) ∈ P.roles) (hz : C.l₀ i S*S.z ≪ₐ S.y) :
    C.l₀ i S*S.vy (C.vector i) ∼ₐ -C.sign*S.y := by
  have hn : scalar tiny |C.side i (V.height i)| ≠ 0 := scalar_nonzero (hv.speed hi)
  have he : scalar tiny (C.side i (V.height i)) = scalar tiny |C.side i (V.height i)| * (-C.sign) :=
    congrArg (scalar tiny) (hv.side_sign hi)
  have hu := pow_ne_zero (V.height i) h.xp.ne'
  have hy : S.z ≪ₐ S.x^(V.height i) := by
    refine Faint.cancel ?_ (h.weight hv hi).ne'
    rw [mul_comm,mul_comm _ (C.unit _ _)]
    apply hz.trans
    have hh := (hv.l_size hi S).2.mul_right (S.x^(V.height i))
    rwa [div_mul_cancel₀ _ hu] at hh
  have ht := (h.toBasic.transverse C hv.ready (h.lateral hi).1
    (h.lateral hi).2.1 hy).mul_left (C.l₀ i S)
  rwa [C.l_eq,he,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hn,mul_right_comm _ (-C.sign),
    div_mul_cancel₀ _ hu,mul_comm S.y] at ht

end Report
end Spot
end FastSector

end STLC3
