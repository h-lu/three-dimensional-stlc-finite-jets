/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Gain
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame

open STLC3.System

variable {m : ℕ} {X : System m} {F : Frame} {A : PriceData X} {B : PriceData X.opposite}
    {a c C H : ℝ} {b : ℝ≥0}

/-- The consequence of the ray estimates needed for the *ordering* step
only. Each comparison follows a specified pair of plans. The two physical
initial points may change in height, but each trajectory is an actual
solution with the original, prescribed durations. -/
def ReturnBound (F : Frame) (A : PriceData X) (B : PriceData X.opposite)
    (a c C H : ℝ) : Prop :=
  ∀ s ∈ A.S, ∀ t ∈ B.S, ∃ d e : ℝ,
    ‖F.vertical d‖ ≤ H*(s.2+t.2) ∧ c*(s.2+t.2) ≤ d+e ∧
    ‖s.1-F.vertical d‖ + A.B.M*A.T ≤ A.B.r ∧
    ‖s.1-F.vertical d‖ + A.B.M*A.T + B.B.M*B.T ≤ B.B.r ∧
    ∀ w : Plan m, w.layout = A.L → w.Positive → w.time ≤ A.T →
    ∀ v : Plan m, v.layout = B.L → v.Positive → v.time ≤ B.T →
    ∀ r y, Motion A.B (w.schedule.play ()).val w.time (s.1-F.vertical d) r →
      Motion B.B (v.schedule.play ()).val v.time y r →
      F.gain a y (t.1+F.vertical e) ≤ C*(w.time+v.time)*(s.2+t.2)

/-- Pairwise gap for all points of the plane, before minimizing over plans.
The time condition uses only the two total budgets. -/
theorem ReturnBound.separated (h : F.ReturnBound A B a c C H)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ (b:ℝ)/4) (hc : 0 < c) (hH : 0 ≤ H)
    (hsmall : max C (F.gainConstant a A.B.K B.B.K H) * (A.T+B.T) ≤
      min (1/4) (min ((b:ℝ)/8) (c/4))) :
    F.Separated A B b (min ((b:ℝ)/4) (c/4)) := by
  intro x p hp q hq
  obtain ⟨s,hs,w,hl,hw,ht,rfl⟩ := hp
  obtain ⟨t,ht',v,hl',hv,hu,rfl⟩ := hq
  obtain ⟨d,e,hd,hde,hz,hj,hgain⟩ := h s hs t ht'
  have hw₀ := hw.time_nonneg
  have hv₀ := hv.time_nonneg
  have hsum := add_nonneg hw₀ hv₀
  have hweight := add_nonneg (A.weights _ hs) (B.weights _ ht')
  have hsize := add_le_add (le_refl ‖s.1-F.vertical d‖)
    (mul_le_mul_of_nonneg_left ht A.B.Mpos.le)
  obtain ⟨r,y,hr,hy,h₁⟩ := F.gain_test x (A.motion hs hw ht) (B.motion ht' hv hu)
    ((w.schedule.play ()).admissible _) ((v.schedule.play ()).admissible _)
    hw₀ hv₀ (ht.trans_lt (A.small.trans_lt A.chart.hor))
    (hu.trans_lt (B.small.trans_lt B.chart.hor)) ha hH hweight hd hde (hsize.trans hz)
    ((add_le_add hsize (mul_le_mul_of_nonneg_left hu B.B.Mpos.le)).trans hj)
  have h₂ := hgain w hl hw ht v hl' hv hu r y hr hy
  let K := F.gainConstant a A.B.K B.B.K H
  have hk : 0 ≤ K := F.gainConstant_nonneg ha A.B.Kpos.le B.B.Kpos.le hH
  have he := (mul_le_mul_of_nonneg_left (add_le_add ht hu)
    (hk.trans (le_max_right C K))).trans hsmall
  obtain ⟨he₀,he'⟩ := le_min_iff.mp he
  obtain ⟨heb,hec⟩ := le_min_iff.mp he'
  have h₃ := mul_le_mul_of_nonneg_right (le_max_right C K) hsum
  have h₄ := mul_le_mul_of_nonneg_right (le_max_left C K) hsum
  apply gap_of_bounds (a := a) (J := F.gain a y (t.1 + F.vertical e))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hweight hb hc hab he₀ heb hec
  · refine le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h₃ ?_)) h₁
    exact add_nonneg (add_nonneg (abs_nonneg _) (add_nonneg
      (norm_nonneg _) (norm_nonneg _))) hweight
  · exact h₂.trans (mul_le_mul_of_nonneg_right h₄ hweight)

end Frame
end STLC3
