/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CorePiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {a f e : β × ℝ → ℝ} {p : β × ℝ → Pair}


theorem Pilot.core {M : Pattern} (P : Pilot V D a p f) (hp : M.On V f)
    (hz : ∀ᶠ i in V, a (i,0) = 0) (hL : ∀ᶠ i in V, 0 ≤ (D i).L 0) :
    Core V D M (Row.centreD ∘ D) := by
  obtain ⟨C,hC,hc⟩ := P.regular.L_bound
  obtain ⟨e,E⟩ := P.correct
  refine ⟨C,hC,?_⟩
  intro η δ τ hη hδ hτ
  obtain ⟨r,hr,hw⟩ := hp
  obtain ⟨b,hb,h⟩ := local_interval (((P.near E).zone hδ).and ((P.inside E).and
    ((pack_analytic (P.boost_pack E)).and ((P.boost_bound E).and (P.reference E hη)))))
  let w := min τ (min b r)
  have hw₀ : 0 < w := lt_min hτ (lt_min hb hr)
  have hb₀ : w ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀ : w ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨w/4,by positivity,?_⟩
  filter_upwards [h,hw,hL,hc,P.fee_bound hz,P.fee] with i hi hw hL hc hd hf
  let B := fun s => (corrected D a p e (i,s)).2
  let A := fun s => a (i,s)
  have hh (s : ℝ) (hs : s ∈ Icc 0 w) := hi s ⟨hs.1,hs.2.trans hb₀⟩
  refine ⟨(A 0,B 0),(A w,B w),(hh 0 (left_mem_Icc.mpr hw₀.le)).2.1.1,
    (hh w (right_mem_Icc.mpr hw₀.le)).2.1.1,Or.inr ?_⟩
  refine ⟨w,(D i).L 0,1,fun s => f (i,s),A,B,fun s => boost D a p e (i,s),
    ⟨hw₀,min_le_left _ _⟩,⟨hL,(le_abs_self _).trans hc⟩,Or.inr rfl,
    hw w ⟨hw₀.le,hr₀⟩,rfl,rfl,fun s hs => (hh s hs).1,?_,?_,fun s hs => (hh s hs).2.2.2.2⟩
  · intro s hs
    exact (hh s hs).2.2.1.continuousAt.continuousWithinAt
  intro s hs
  have hk := (hh s hs).2.2.2.1
  refine ⟨(half_pos hf).le.trans hk,?_⟩
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans (by dsimp; linarith only [hd]) hk) hw₀.le

namespace Joint
variable (J : Joint U V Y) (h : ∀ᶠ i in U, Thin V (sectionAt Y i))
include J h


theorem cores : ∃ M : Pattern, ∀ᶠ i in U, Core V (rows (sectionAt Y i)) M
    (Row.centreD ∘ (rows (sectionAt Y i))) := by
  obtain ⟨M,hM⟩ := J.profiles h
  refine ⟨M,?_⟩
  filter_upwards [h,hM] with i hi h'
  obtain ⟨v,u,hv,hm⟩ := h'
  apply (hv.pilot_path hi).core hm _ (hi.positive.mono fun _ hj => hj.le)
  filter_upwards [hv.initial] with j hj
  simp [follow,paramTime,hj]

end Joint
end Comparison
end STLC3
