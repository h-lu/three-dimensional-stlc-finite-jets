/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledPair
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

lemma entry_stop (f : Family B D F i X univ K) (j : Fin n) :
    ∀ᶠ t in 𝓝 (0:ℝ), f.suffix t j.val (f.entry j t) = f.stop t := by
  have ht := (f.dur_analytic.prod f.start_analytic).continuousAt.tendsto
  rw [dur_zero,start_zero] at ht
  have hy := f.entry_analytic j |>.continuousAt.tendsto
  rw [f.entry_zero] at hy
  have hd : Tendsto (fun t => (t,f.entry j t)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds hy
  filter_upwards [hd.eventually (f.suffix_step j),ht.eventually (split_at i X j)]
    with t he hi
  rw [he]
  exact hi.symm

lemma suffix_undo (f : Family B D F i X univ K) (h : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℝ × State), undo i X (last h (f.dur z.1),f.suffix z.1 h z.2) = z.2 :=
  (f.suffix_limit h).eventually (X.run_inverse (slots_based i))

namespace ScaledPair
variable (A : ScaledPair f u s j k E)
    {r : α × Times n × E → E}

lemma position (hr : Shift u r) (he : A.Arrives r l.val) :
    ∀ᶠ a in u, A.φ (a,r (a,A.τ a,0)) = f.entry l (s a) := by
  have hx := hr.small.comp (Shift.atTime (E := E) A.time)
  have hq := A.center.comp (tendsto_id.prodMk hx)
  have hy := (f.entry_analytic l).continuousAt.tendsto
  rw [f.entry_zero] at hy
  filter_upwards [(A.small.prodMk_nhds hq).eventually (f.suffix_undo l.val),
    (A.small.prodMk_nhds (hy.comp A.small)).eventually (f.suffix_undo l.val),
    A.stop,A.small.eventually (f.entry_stop l),(box_zero u E).eventually he]
    with a h₁ h₂ h₃ h₄ h₅
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  simp only [Function.comp_apply,id_eq]
  rw [← h₅,h₃,h₄]

def velocity (l : Fin n) :=
  limUnder (u : Filter α) fun a => A.U l (a,0)

def slope (l : Fin n) :=
  limUnder (u : Filter α) fun a => fderiv ℝ (fun x => A.U l (a,x)) 0

lemma field_limit (hl : l ∈ Icc j k) :
    Tendsto (A.U l) (Tame.Preparation.box u E) (𝓝 (A.velocity l)) := by
  obtain ⟨v,hv⟩ := (A.field l hl).pack.limit
  have he := hv.comp (box_zero u E)
  unfold Function.comp at he
  rwa [velocity,he.limUnder_eq]

lemma velocity_limit (hl : l ∈ Icc j k) :
    Tendsto (fun a => A.U l (a,0)) (u : Filter α) (𝓝 (A.velocity l)) :=
  (A.field_limit hl).comp (box_zero u E)

lemma entering (hr : Shift u r) (hl : l ∈ Icc j k) :
    Tendsto (fun a => A.U l (a,r (a,A.τ a,0))) (u : Filter α) (𝓝 (A.velocity l)) :=
  (A.field_limit hl).comp (tendsto_id.prodMk (hr.small.comp (Shift.atTime A.time)))

lemma slope_limit [CompleteSpace E] (hl : l ∈ Icc j k) :
    Tendsto (fun a => fderiv ℝ (fun x => A.U l (a,x)) 0) (u : Filter α) (𝓝 (A.slope l)) := by
  obtain ⟨v,hv⟩ := (pack_fderiv (A.field l hl).pack).limit
  have he := hv.comp (box_zero u E)
  unfold Function.comp at he
  rw [slope,he.limUnder_eq]
  exact he

end ScaledPair
end Hierarchy.Family
end STLC3
