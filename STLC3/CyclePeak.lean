/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CycleRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

namespace Drawn
variable (H : Drawn f G r)

open IntervalChain IntervalChain.Place
variable [Fintype κ] {A : κ → ℝ} {d : ℕ} (h : G.Limits d A D₀)
  {z : Place N (Value tiny)}
include H h

lemma no_pair {δ : ℝ} (hd : 0 < δ)
    (hk : (Fintype.card (κ ⊕ Option κ) : ℝ)*(Fintype.card κ*(3*δ)) < 1)
    (hxy : x ≤ y) (hw : G.Directed d A D₀ δ x y)
    (hg : ∀ a b : Fin N, x ≤ a → b ≤ y → a.val+1 = b.val →
      max (G.bracket a b) 0 ≲ₐ G.fare D₀)
    (hc : Blocks (Icc x y) 2 (Cycle G.l G.E)) : False := by
  obtain ⟨z,hz,hm⟩ := h.peak (enter_mono hxy)
  obtain ⟨t,ht⟩ := h.ray_lower z
  cases t with
  | inr t =>
    have hs := (finite_scalar (Fintype.card (κ ⊕ Option κ))).mul_faint
      (Faint.abs_left.mpr (H.peak_rows h hc hz hm t))
    rw [one_mul] at hs
    exact (hs.lt one_pos).not_ge (ht.trans (le_abs_self _))
  | inl t =>
    obtain ⟨W,hi,hc⟩ := hc
    have he := hi 0 (by decide)
    have hr := (hc 0 (by decide)).rise (w := fun r => G.ray d A D₀ z (.inl r))
      (h.ray_start z) (mul_nonneg (by norm_num : (0:Value tiny) ≤ 3) (scalar_pos.mpr hd).le)
      (fun a b ha hb e => h.budge hd hw hz (he.1.1.trans ha) (hb.trans he.2.2) e
        (hg _ _ (he.1.1.trans ha) (hb.trans he.2.2) e)) t
    have hs := ht.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
    rw [← along_nat,← along_nat,← along_num tiny 3,← along_const,← along_mul,← along_mul,
      ← along_mul,← along_one tiny,along_le,eventually_const] at hs
    exact hk.not_ge hs

omit [Fintype κ] in
lemma exceptions (hr : f.Realizes P Q b c) (x : Fin N) :
    Limited (fun a b => ¬ max (G.bracket a b) 0 ≲ₐ G.fare D₀) 3 := by
  intro q u v he ho hp
  exact (H.weak_events hr (h.segments x).start.positive h.below).limited u v he ho
    (fun a => ⟨h.edge (he a),h.fast _ (right_mem_Icc.mpr zero_le_one),
      h.fast _ (left_mem_Icc.mpr zero_le_one),hp a⟩)

end Drawn
end Hierarchy.Family
end STLC3
