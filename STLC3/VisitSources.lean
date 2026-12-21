/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f}
namespace Visit
variable (w : f.Visit)

variable {M N : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

lemma up_time (h : f.Realizes P Q b c) :
    Tendsto (fun s => (w.up s).time) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  squeeze_zero' (w.slice.mono fun _ hs => hs.before.time_nonneg)
    (w.slice.mono fun _ hs => hs.time_le) (h.time_zero.comp w.right)

lemma down_time (h : f.Realizes P Q b c) :
    Tendsto (fun s => (w.down s).time) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  squeeze_zero' (w.slice.mono fun _ hs => hs.after.time_nonneg)
    (w.slice.mono fun _ hs => hs.rest_le) (h.time_zero.comp w.right)

lemma nonzero (h : f.Realizes G.left G.right b c) (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), F.P (w.q s) ≠ 0 := by
  filter_upwards [w.slice,w.right.eventually (h.no_return hc hb hB)] with s hs hn
  rw [← w.up_eq]
  exact (hn hs).1

lemma saved (h : f.Realizes G.left G.right b c) (hb : 0 < b) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ y ∈ G.left.S, w.gamma s ≤
        r * (F.Z y.1 - F.Z (w.q s) + 2*b*‖F.P y.1 - F.P (w.q s)‖)) ∧
      ∀ y ∈ G.right.S, F.gain α (w.q s) y.1 ≤ 0 := by
  let A := F.restartRate b G.left.B
  have ht := ((w.down_time h).const_mul A).const_add 1
  rw [mul_zero,add_zero] at ht
  filter_upwards [w.slice,w.right.eventually (h.source_bounds hb),w.gamma_cost,
    w.gamma_nonneg,ht.eventually_le_const hr] with s hs hh he hn ht'
  have hv := hh hs
  dsimp only at hv
  rw [w.up_eq,← he] at hv
  refine ⟨fun y hy => ?_,hv.2⟩
  have h₁ := hv.1 y hy
  have h₂ : 0 < 1 + A * (w.down s).time :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (F.restartRate_nonneg _ _) hs.after.time_nonneg)
  exact h₁.trans (mul_le_mul_of_nonneg_right ht' (nonneg_of_mul_nonneg_right (hn.trans h₁) h₂))

/-- Simultaneous comparisons against all original forward and reverse
sources after the height correction. -/
theorem both (h : f.Realizes G.left G.right b c) (hb : 0 < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ y ∈ G.left.S, F.gain (2*b) y.1 (w.raised s) ≤ 0) ∧
      ∀ y ∈ G.right.S, F.gain α (w.raised s) y.1 ≤ 0 := by
  obtain ⟨r,hr,hh⟩ := w.margin
  filter_upwards [w.saved h hb hr,hh,w.height_nonneg] with s hs hu hl
  constructor
  · intro y hy
    have he := le_of_mul_le_mul_left (hu.trans (hs.1 y hy)) (zero_lt_one.trans hr)
    rw [Frame.gain,w.raised_P,w.raised_Z]
    linarith
  intro y hy
  have he := hs.2 y hy
  rw [Frame.gain] at he
  rw [Frame.gain,w.raised_P,w.raised_Z]
  linarith

theorem small (h : f.Realizes G.left G.right b c) (hb : 0 < b) (ha : α ≤ 2*b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      |F.Z (w.q s)| ≤ 2*b*‖F.P (w.q s)‖ ∧ |F.Z (w.raised s)| ≤ 2*b*‖F.P (w.q s)‖ ∧
      w.gamma s ≤ 8*b*‖F.P (w.q s)‖ := by
  filter_upwards [w.saved h hb (show (1:ℝ) < 2 by norm_num),w.both h hb,
    w.height_nonneg] with s hs hh hn
  have hu := hs.1 _ G.left.origin
  have hv := hh.1 _ G.left.origin
  have hl := hs.2 _ G.right.origin
  simp only [Frame.gain,Prod.fst_zero,map_zero,sub_zero,zero_sub,norm_neg,w.raised_Z,w.raised_P]
    at hu hv hl
  have hl' := mul_le_mul_of_nonneg_right ha (norm_nonneg (F.P (w.q s)))
  rw [w.raised_Z]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

end Visit
end Hierarchy.Family
end STLC3
