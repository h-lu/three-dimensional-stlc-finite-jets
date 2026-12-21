/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotMagnitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

open Tame.Preparation Scale
variable {w : f.Visit} {l : Label m}


lemma project_upper (hn : w.Negative (X.vertex l))
    (hπ : AnalyticAt ℝ π 0) (hz : fderiv ℝ π 0 (F.point 0 1) = 0) :
    along tiny (Turn.projected π w.q (X.vertex l)) ≲ₐ along tiny (w.cross (X.vertex l)) := by
  obtain ⟨p⟩ := A.arc w
  have ha : α ≤ 2*b := by linarith [A.penalty,show 0 < (b:ℝ) from A.width]
  have he := hn.true_error p A.actual A.width ha (X.velocity_analytic (corner l)) (A.crossing hn)
    hπ hz one_pos
  let a := Turn.area F (fderiv ℝ π 0)
  have ht := (w.jac_limit hπ hz).abs.eventually_le_const (lt_add_one |a|)
  apply Transport.Slot.limited (C := 1+(|a|+1))
  apply Eventually.filter_mono tiny_le
  filter_upwards [he,ht,w.normal_unit,w.projected,
    (chain hπ w.q_analytic w.q_zero).filter_mono nhdsWithin_le_nhds] with s hs ht hu hq hd
  have hh := (det_error hu (fderiv ℝ π (w.q s)) (radial w.q s) (X.vertex l (w.q s)))
  rw [Turn.projected,hd,Visit.cross,hq.1,add_mul]
  rw [Visit.cross,hq.1] at hs
  have tri (x y z r t : ℝ) (he : |x-y*z| ≤ r) (ht : |y| ≤ t) : |x| ≤ r+t*|z| := by
    have hu := abs_add_le (x-y*z) (y*z)
    rw [sub_add_cancel,abs_mul] at hu
    exact hu.trans (add_le_add he (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
  exact tri _ _ _ _ _ (hh.trans hs) ht

lemma project_lower (hn : w.Negative (X.vertex l))
    (hπ : AnalyticAt ℝ π 0) (hz : fderiv ℝ π 0 (F.point 0 1) = 0)
    (hd : Turn.area F (fderiv ℝ π 0) ≠ 0) :
    along tiny (w.cross (X.vertex l)) ≲ₐ along tiny (Turn.projected π w.q (X.vertex l)) := by
  obtain ⟨p⟩ := A.arc w
  have ha : α ≤ 2*b := by linarith [A.penalty,show 0 < (b:ℝ) from A.width]
  have he := hn.project_true p A.actual A.width ha (X.velocity_analytic (corner l))
    (A.crossing hn) hπ hz hd
  apply Transport.Slot.limited (C := 2/|Turn.area F (fderiv ℝ π 0)|)
  filter_upwards [he.filter_mono tiny_le] with s hs
  rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr hd),mul_comm]
  exact hs.2

end Scene
end Hierarchy.Family
end STLC3
