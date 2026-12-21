/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotVelocity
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

structure Pivot (S : Spot) (P : Pattern C) (e : FastLabel F X) : Prop extends S.Report P where
  valid : P.Valid
  quiet : P.Quiet
  member : (e.val,true) ∈ P.roles
  yterm : S.FrontTerm (fun p => ground (C.cy e) p - p.2)
  zterm : S.FrontTerm (ground (C.cz e))

namespace Pivot
variable (h : S.Pivot P e)
include h

lemma positive : 0 < C.stretch e :=
  C.stretch_pos e (h.valid.radial _ h.member)

lemma rise (hi : (i,true) ∈ P.roles) : S.x*S.floor.vz (C.vector i) ≪ₐ P.G S := by
  have hu : C.d₀ i S * S.floor.vz (C.vector i) - scalar tiny (P.A i)*P.G S ≪ₐ P.G S :=
    h.scaled hi
  rw [h.quiet _ hi,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at hu
  exact ((h.valid.d_size hi S).2.mul_right _).faint hu

lemma drift (hi : (i,true) ∈ P.roles) : S.x*S.floor.vy (C.vector i) ≪ₐ S.y := by
  have hu := h.toReport.planar.d_drift h.valid hi (by rw [floor_z,mul_zero]; exact no_cost _)
  exact ((h.valid.d_size hi S).2.mul_right _).faint hu

lemma fixed_x (hf : AnalyticAt ℝ f 0) (hv : S.floor.acted C e f = 0)
    (hy : S.atPlane (Monom.dy (ground f)) ≲ₐ R) (hg : P.G S ≲ₐ R) :
    S.atPlane (Monom.dx (ground f)) ≪ₐ R := by
  rw [h.toBasic.ground_x hf]
  rw [h.toBasic.ground_y hf] at hy
  have hz := ((h.rise h.member).trans hg).mul_bound
    (h.toBasic.planar.majorant (grad_an hf eZ))
  have ht := ((h.drift h.member).mul_right (S.floor.eval (grad f eY))).trans hy
  have he : S.floor.vx (C.vector e)*(S.x*S.floor.eval (grad f eX)) ≪ₐ R := by
    have hm := (no_cost R).sub (ht.add hz)
    rw [acted] at hv
    convert hm using 1
    linear_combination S.x * hv
  have hb := (scalar_lower (C.U_ne e.property)).trans
    (h.toBasic.planar.radix C e.property).lower
  have hn := hb.mul_right (S.x*S.floor.eval (grad f eX))
  rw [one_mul] at hn
  exact hn.faint he

lemma y_dx : S.atPlane (Monom.dx (ground (C.cy e))) ≪ₐ S.y := by
  apply h.fixed_x (C.cy_an e) (h.toBasic.planar.location C e).1 _ (h.bound h.valid)
  rw [h.toBasic.ground_y (C.cy_an e)]
  exact (same _).mul_bound (h.toBasic.planar.majorant (grad_an (C.cy_an e) eY))

lemma y_dy : S.atPlane (Monom.dy (ground (C.cy e))) ∼ₐ S.y := by
  have hu := h.toBasic.planar.value (grad_an (C.cy_an e) eY)
  rw [C.change_dy,show scalar tiny 1 = 1 from rfl] at hu
  rw [h.toBasic.ground_y (C.cy_an e)]
  show S.y*S.floor.eval (grad (C.cy e) eY) - S.y ≪ₐ S.y
  simpa only [mul_sub,mul_one] using ((same S.y).mul_small hu)

end Pivot
end Spot
end FastSector

end STLC3
