/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {A : κ → ℝ} {D : ℝ → ℝ}

variable {M J : Value tiny} {δ : ℝ}

variable [Fintype κ] {q : κ ⊕ Option κ}

namespace Limits
variable (h : B.Limits m A D)
include h

lemma peak (hxy : x ≤ y) :
    ∃ z ∈ Icc x y, ∀ t ∈ Icc x y, B.lengthAt m A D t ≤ B.lengthAt m A D z := by
  obtain ⟨H⟩ := h.runs
  have hm : ∀ᶠ s in tiny, ∃ t ∈ Icc (B.time x s) (B.time y s),
      ∀ v ∈ Icc (B.time x s) (B.time y s),
        ‖B.W m A D s 0 v‖ ≤ ‖B.W m A D s 0 t‖ := by
    filter_upwards [h.differential H x.slot,along_le.mp (h.positive.mono hxy),
      along_nn.mp (h.positive.interval x).1,along_le.mp (h.positive.interval y).2]
      with s hd he hx hy
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he)
      ((hd.regular 0 (by omega)).continuousOn.norm.mono
        ((Icc_subset_Icc hx hy).trans Icc_subset_uIcc))
  obtain ⟨t,ht⟩ := select_eventually hm
  obtain ⟨z,hz,hzt⟩ := h.positive.full hxy t (along_icc.mpr (ht.mono fun _ e => e.1))
  refine ⟨z,hz,fun v hv => along_le.mpr ?_⟩
  filter_upwards [ht,along_eq.mp hzt,along_le.mp (h.positive.mono hv.1),
    along_le.mp (h.positive.mono hv.2)] with s he hz h₁ h₂
  change ‖B.W m A D s 0 (B.time v s)‖ ≤ ‖B.W m A D s 0 (B.time z s)‖
  rw [hz]
  exact he.2 _ ⟨h₁,h₂⟩

omit h [Fintype κ] in
lemma enter_time (B : Portion κ n) (i : Fin n) :
    B.atTime (enter i) = along tiny (B.start i) := by
  rw [B.time_eq]
  change _ + _ * (0:Value tiny) = _
  rw [mul_zero,add_zero]
  rfl

omit [Fintype κ] in
lemma within_time (hx : x ∈ Icc (enter i) (enter j)) :
    ∀ᶠ s in tiny, B.time x s ∈ Icc (B.start i s) (B.start j s) := by
  apply along_icc.mp
  rw [← enter_time,← enter_time]
  exact ⟨h.positive.mono hx.1,h.positive.mono hx.2⟩

lemma close (hc : B.Directed m A D δ i j) (hx : x ∈ Icc (enter i) (enter j))
    (hy : y ∈ Icc (enter i) (enter j)) (q : κ ⊕ Option κ) :
    |B.ray m A D x q - B.ray m A D y q| ≤ scalar tiny δ := by
  rw [ray,ray,← along_sub,← along_abs]
  apply along_le.mpr
  filter_upwards [hc,h.within_time hx,h.within_time hy,along_pos.mp (h.length_pos x),
    along_pos.mp (h.length_pos y)] with s hh hx hy hx' hy'
  have hn := hh.distance hy hx ⟨norm_pos_iff.mp hy',by simp⟩ ⟨norm_pos_iff.mp hx',by simp⟩
  exact (vec_coord _ q).trans hn.le

end Limits
end Portion
end Transport
end STLC3
