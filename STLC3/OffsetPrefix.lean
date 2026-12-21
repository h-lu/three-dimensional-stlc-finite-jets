/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JointControl
public import STLC3.IndependentVisit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Visit 
variable {w : f.Visit}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma lift_distance (O : Offset F X d w.raised b) :
    along tiny w.height ≲ₐ mag tiny (Turn.offset w.raised X d O.τ) := by
  obtain ⟨p,hp,hm⟩ := w.margin
  obtain ⟨r,hr,hr'⟩ := exists_between hp
  have hr₀ := zero_lt_one.trans hr
  let z := Turn.offset w.raised X d O.τ
  let c := ‖F.Z‖ + 2*b*‖F.P‖
  refine Slot.limited (C := max (r*c/(p-r)) c) ?_
  have hs := Turn.both_directions X d A.stage.left.pos A.stage.right.pos O.regular O.zero
  filter_upwards [hs.filter_mono (tiny_le.trans nhdsWithin_le_nhds),
    (w.saved A.actual A.width hr).filter_mono tiny_le,hm.filter_mono tiny_le,
    w.height_nonneg.filter_mono tiny_le] with s hs hv he hn
  change |w.height s| ≤ _ * |‖z s‖|
  rw [abs_of_nonneg hn,abs_of_nonneg (norm_nonneg _)]
  have hz := F.Z.le_opNorm (z s)
  rw [Real.norm_eq_abs] at hz
  have hu := mul_le_mul_of_nonneg_left (F.P.le_opNorm (z s))
    (by positivity : 0 ≤ 2*(b:ℝ))
  have hl : |F.Z (z s)| + 2*b*‖F.P (z s)‖ ≤ c*‖z s‖ := by unfold c; linarith
  have hj : F.Z (z s) = F.Z (w.q s) + w.height s - F.Z (Turn.axis X d O.τ s) := by
    rw [show z s = Turn.offset w.raised X d O.τ s from rfl,Turn.offset,map_sub,w.raised_Z]
  have hi : F.P (z s) = F.P (w.q s) - F.P (Turn.axis X d O.τ s) := by
    rw [show z s = Turn.offset w.raised X d O.τ s from rfl,Turn.offset,map_sub,w.raised_P]
  rcases le_total 0 (O.τ s) with hh|hh
  · have ha := hv.1 (Turn.axis X d O.τ s,0) (A.stage.first ⟨hs.1 hh,rfl⟩)
    dsimp only at ha
    rw [norm_sub_rev,← hi] at ha
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hr')]
    have hd := mul_le_mul_of_nonneg_left ((add_le_add_left (neg_le_abs (F.Z (z s)))
      (2*b*‖F.P (z s)‖)).trans hl) hr₀.le
    rw [hj] at hd
    linarith
  have ha := hv.2 (Turn.axis X d O.τ s,0) (A.stage.last ⟨hs.2 hh,rfl⟩)
  dsimp only [Frame.gain] at ha
  rw [← hi] at ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hd := (add_le_add_left (le_abs_self (F.Z (z s))) (2*b*‖F.P (z s)‖)).trans hl
  rw [hj] at hd
  linarith [mul_le_mul_of_nonneg_right (A.penalty.trans
    (le_mul_of_one_le_left b.coe_nonneg one_le_two)) (norm_nonneg (F.P (z s)))]
end Scene
end Hierarchy.Family

end STLC3
