/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceParts
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family.Node
open Positions

variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {Q : Set State} {f : Family B D F i X Q K}
    {I : List (Label m)} (h : f.Node a I)

def slot (g : Fin B) (x : Fin (band B f.depth.val)) : Fin n :=
  ⟨a+(g.val * band B f.depth.val + x.val),by
    have he := h.bound
    rw [h.depth,width_band] at he
    have hh := Nat.mul_le_mul_right (band B f.depth.val) g.isLt
    rw [Nat.succ_mul] at hh
    exact (Nat.add_lt_add_left ((Nat.add_lt_add_left x.isLt _).trans_le hh) _).trans_le he⟩

lemma numbering (k : Fin D) (hk : f.depth ≤ k) (hb : 0 < B) :
    ∃ c : ℕ, ∀ g x, grid B D k.val (h.slot g x).val =
      c + if k = f.depth then g.val else 0 := by
  have ha := h.aligned
  rw [h.depth] at ha
  obtain ⟨c,hc⟩ := ha.group hb k.val hk
  exact ⟨c,fun g x => by simpa only [slot,Fin.val_inj] using hc _ g.isLt _ x.isLt⟩

lemma uniform (g : Fin B) (x y : Fin (band B f.depth.val)) (z : Times n × ℝ) :
    f.scale z (h.slot g x) = f.scale z (h.slot g y) := by
  unfold scale moving
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  split
  · next hk =>
    obtain ⟨c,hc⟩ := h.numbering k hk (Nat.zero_lt_of_lt g.isLt)
    rw [power,power,hc,hc]
  · rfl

lemma consecutive {g r : Fin B} (hgr : r.val = g.val + 1)
    (x y : Fin (band B f.depth.val)) (z : Times n × ℝ) :
    f.scale z (h.slot g x) = f.layer z f.depth * f.scale z (h.slot r y) := by
  let b := fun k : Fin D => if k = f.depth then f.layer z k else 1
  have hb : ∏ k, b k = f.layer z f.depth := by simp [b]
  suffices he : moving B f.depth (f.layer z) (h.slot g x) =
      (∏ k, b k) * moving B f.depth (f.layer z) (h.slot r y) by
    rw [scale,scale,he,hb,mul_left_comm]
  rw [moving,moving,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : f.depth ≤ k
  · obtain ⟨c,hc⟩ := h.numbering k hk (Nat.zero_lt_of_lt g.isLt)
    rw [ite_eq_left hk,ite_eq_left hk,power,power,hc,hc]
    by_cases he : k = f.depth
    · have hl := (grid_le B D k.val (h.slot r y).val).trans_lt (h.slot r y).isLt
      rw [hc,ite_eq_left he,hgr] at hl
      rw [ite_eq_left he,ite_eq_left he,hgr,
        show n - (c + g.val) = n - (c + (g.val+1)) + 1 by omega,pow_succ']
      simp only [b,ite_eq_left he]
    simp [he,b]
  have hne : k ≠ f.depth := (lt_of_not_ge hk).ne
  simp [hk,b,hne]

/-- All earlier units cancel, including all choices made in higher
levels. The ratio of the two scales is exactly the inverse depth variable. -/
theorem diverges {g r : Fin B} (hgr : r.val = g.val + 1)
    (x y : Fin (band B f.depth.val)) :
    Tendsto (fun s => f.scale (f.theta,s) (h.slot r y) /
      f.scale (f.theta,s) (h.slot g x)) (𝓝[>] (0:ℝ)) atTop := by
  have ht : Tendsto (fun s => s^f.exponent) (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨f.germ.time_limit,
      eventually_mem_nhdsWithin.mono (fun s hs => show 0 < s^f.exponent from pow_pos (show 0 < s from hs) _)⟩
  apply (tendsto_inv_nhdsGT_zero.comp ht).congr'
  filter_upwards [f.germ.line,(Param.vertical f.theta).eventually f.scale_pos,
    self_mem_nhdsWithin] with s hs hp ht
  have he : f.layer (f.theta,s) f.depth = s^f.exponent := hs.1.2.1
  rw [h.consecutive hgr x y,he,mul_comm (s^f.exponent),← div_div,
    div_self (hp ht _).ne',one_div]
  rfl

end Hierarchy.Family.Node
end STLC3
