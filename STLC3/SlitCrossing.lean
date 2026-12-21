/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlitAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Rectangle
variable {X Y U V : UnitTime → ℝ} {s t : UnitTime} {x y u v a b : ℝ}



lemma recover (ha : 0 < radius x y) (he : mag x y = mag u v)
    (hr : radius x y = radius u v) : y = v ∧ |x| = |u| := by
  rw [mag,mag,← hr,add_right_inj] at he
  have h := congrArg (· * radius x y) he
  simp only [div_mul_cancel₀ _ ha.ne'] at h
  subst v
  exact ⟨rfl,add_right_cancel hr⟩

namespace Slit
variable (h : Slit X Y) (h' : Slit U V)

include h h'

lemma same_point (he : angle X Y s = angle U V t)
    (hr : radius (X s) (Y s) = radius (U t) (V t)) : X s = U t ∧ Y s = V t := by
  have hm : mag (X s) (Y s) = mag (U t) (V t) := by rw [← h.abs_angle,← h'.abs_angle,he]
  obtain ⟨hy,hx⟩ := recover (h.away s) hm hr
  refine ⟨?_,hy⟩
  rcases abs_eq_abs.mp hx with hx | hx
  · exact hx
  have hv := h.compatible s
  rw [he,hx,mul_neg] at hv
  have hz := mul_eq_zero.mp (le_antisymm (h'.compatible t) (neg_nonpos.mp hv))
  rcases hz with hz|hz
  · rw [(h.negative_axis (he.trans hz)).1,(h'.negative_axis hz).1]
  rw [hx,hz,neg_zero]

/-- Following the second path up to the meeting point and the first
from the meeting point encounters the opposite half of the section. -/
lemma opposite (he : angle X Y s = angle U V t) :
    (∃ w ∈ Icc (0:UnitTime) t, U w = 0 ∧ V w < 0) ∨
    ∃ w ∈ Icc s (1:UnitTime), X w = 0 ∧ Y w < 0 := by
  rcases le_total 0 (angle U V t) with ha|ha
  · obtain ⟨w,hw,hh⟩ := intermediate_value_Icc (show (0:UnitTime) ≤ t from t.2.1)
      h'.angle_cont.continuousOn (show (0:ℝ) ∈ Icc (angle U V 0) (angle U V t) from
        ⟨by rw [h'.start_angle]; norm_num,ha⟩)
    exact .inl ⟨_,hw,h'.negative_axis hh⟩
  obtain ⟨w,hw,hh⟩ := intermediate_value_Icc (show s ≤ (1:UnitTime) from s.2.2)
    h.angle_cont.continuousOn (show (0:ℝ) ∈ Icc (angle X Y s) (angle X Y 1) from
      ⟨he.le.trans ha,by rw [h.finish_angle]; norm_num⟩)
  exact .inr ⟨_,hw,h.negative_axis hh⟩

theorem cross (ha : Y 0 < V 0) (hb : V 1 < Y 1) :
    ∃ s t : UnitTime, X s = U t ∧ Y s = V t ∧
      ((∃ w ∈ Icc (0:UnitTime) t, U w = 0 ∧ V w < 0) ∨
       ∃ w ∈ Icc s (1:UnitTime), X w = 0 ∧ Y w < 0) := by
  have he : (radius (X 0) (Y 0)-radius (U 0) (V 0)) *
      (radius (X 1) (Y 1)-radius (U 1) (V 1)) < 0 := by
    simp only [radius,h.start.1,h'.start.1,h.finish.1,h'.finish.1,abs_zero,zero_add,
      abs_of_pos h.start.2,abs_of_pos h'.start.2,abs_of_pos h.finish.2,abs_of_pos h'.finish.2]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)
  obtain ⟨s,t,he,hr⟩ := intersect h.angle_cont h.radius_cont h'.angle_cont h'.radius_cont
    h.start_angle h'.start_angle h.finish_angle h'.finish_angle h.bound h'.bound he
  exact ⟨s,t,(h.same_point h' he hr).1,(h.same_point h' he hr).2,h.opposite h' he⟩

end Slit
end Rectangle

end STLC3
