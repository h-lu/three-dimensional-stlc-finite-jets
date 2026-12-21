/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {κ : Type} {n k p q : ℕ} {i j a b : Fin n} {l : Fin n → κ} {r : κ}
    {P : Fin n → Fin n → Prop}

open Place

lemma Blocks.twice (h : Blocks (Icc i j) 2 (Cycle l r)) (t : κ) :
    ∃ a ∈ Ico i j, ∃ b ∈ Ico i j, a < b ∧ l a = t ∧ l b = t := by
  obtain ⟨W,hw,hc⟩ := h
  obtain ⟨a,ha,he⟩ := (hc 0 (by decide)).2.2 t
  obtain ⟨b,hb,hf⟩ := (hc 1 (by decide)).2.2 t
  exact ⟨a,Ico_subset_Ico (hw 0 (by decide)).1.1 (hw 0 (by decide)).2.2 ha,
    b,Ico_subset_Ico (hw 1 (by decide)).1.1 (hw 1 (by decide)).2.2 hb,
    ha.2.trans_le ((W.gap 0 1 (by decide) (by decide)).trans hb.1),he,hf⟩

lemma leave_mem (ha : a ∈ Ico i j) :
    leave a ∈ Icc (enter (R := Scale.Value Tame.Preparation.tiny) i) (enter j) :=
  ⟨(enter_mono ha.1).trans (Place.right (enter a)), Place.le_iff.mpr (.inl ha.2)⟩

end IntervalChain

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

lemma peak_fare (hc : Blocks (Icc x y) 2 (Cycle G.l G.E))
    (hz : ∀ t ∈ Icc (IntervalChain.Place.enter x) (IntervalChain.Place.enter y), G.lengthAt d A D₀ t ≤ G.lengthAt d A D₀ z) :
    G.fare D₀ ≲ₐ G.T * G.lengthAt d A D₀ z := by
  obtain ⟨t,ht⟩ := h.attained
  obtain ⟨a,ha,b,hb,hab,rfl,hb'⟩ := hc.twice t
  exact (H.repeated hab hb'.symm ht).trans (h.shift_price _ (leave_mem ha) (leave_mem hb) hz)

lemma peak_rows (hc : Blocks (Icc x y) 2 (Cycle G.l G.E))
    (hz : z ∈ Icc (IntervalChain.Place.enter x) (IntervalChain.Place.enter y))
    (hm : ∀ t ∈ Icc (IntervalChain.Place.enter x) (IntervalChain.Place.enter y), G.lengthAt d A D₀ t ≤ G.lengthAt d A D₀ z)
    (t : Option κ) : G.ray d A D₀ z (.inr t) ≪ₐ 1 := by
  have hf := H.peak_fare h hc hm
  apply h.low_faint
  cases t with
  | none =>
    rw [Portion.bottom,div_mul_cancel₀ _ (h.root x).1.ne']
    exact hf
  | some t =>
    rw [h.low,div_mul_cancel₀ _ (h.root x).1.ne']
    obtain ⟨a,ha,_,_,_,rfl,_⟩ := hc.twice t
    have hp : G.priceAt (G.l a) (leave a) ≲ₐ G.fare D₀ := by
      rw [H.pay_eq,Dominated.neg_left]
      exact ((h.below _).mul_left (along tiny G.ξ)).mul_bound (scalar_size _ _)
    simpa only [sub_add_cancel] using
      (h.shift_price (G.l a) (leave_mem ha) hz hm).add (hp.trans hf)

end Drawn
end Hierarchy.Family
end STLC3
