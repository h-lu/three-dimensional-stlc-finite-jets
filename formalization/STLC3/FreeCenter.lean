/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileExtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α β ι : Type} {u : Ultrafilter α} {v : Ultrafilter β}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : α × β → E} {H : (α × ℝ) × β → ℝ} {B : E × ℝ → ℝ}

def tiny := Ultrafilter.of (𝓝[>] (0:ℝ))

lemma tiny_le : (tiny : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _

lemma tiny_pos : ∀ᶠ t : ℝ in tiny, 0 < t := tiny_le self_mem_nhdsWithin

lemma tiny_small {c : ℝ} (hc : 0 < c) : ∀ᶠ t in tiny, t < c :=
  tiny_le (eventually_lt_nhds hc |>.filter_mono nhdsWithin_le_nhds)

lemma tiny_limit : Tendsto id (tiny : Filter ℝ) (𝓝 0) :=
  tiny_le.trans nhdsWithin_le_nhds

lemma avoid_limit (v : Ultrafilter β) (f : β → ℝ) :
    ∀ᶠ t in tiny, ∀ᶠ r in v, |t/2| ≤ |t - f r| := by
  by_cases h : ∀ c : ℝ, 0 < c → ∀ᶠ r in v, f r < c
  · filter_upwards [tiny_pos] with t ht
    filter_upwards [h _ (half_pos ht)] with r hr
    rw [abs_of_pos (half_pos ht)]
    exact le_trans (by linarith : t/2 ≤ t-f r) (le_abs_self _)
  simp only [not_forall] at h
  obtain ⟨c,hc,hf⟩ := h
  have hh : ∀ᶠ r in v, c ≤ f r := by
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall fun r => lt_or_ge (f r) c) with h|h
    · exact (hf h).elim
    exact h
  filter_upwards [tiny_pos,tiny_small (half_pos hc)] with t ht ht'
  filter_upwards [hh] with r hr
  rw [abs_of_pos (half_pos ht)]
  exact le_trans (by linarith : t/2 ≤ -(t-f r)) (neg_le_abs _)

abbrev Centres (u : Ultrafilter α) := tower u tiny

def param (p : α × β → E) (x : (α × ℝ) × β) := p (x.1.1,x.2)

def centre (x : (α × ℝ) × β) := x.1.2

def step (i : α × ℝ) : ℝ := if 0 < i.2 ∧ i.2 ≤ 1 then i.2/2 else 1

lemma step_pos (i : α × ℝ) : 0 < step i := by
  unfold step
  split
  · rename_i h
    exact half_pos h.1
  exact one_pos

lemma step_le (i : α × ℝ) : step i ≤ 1 := by
  unfold step
  split
  · rename_i h
    exact (half_le_self h.1.le).trans h.2
  exact le_rfl

lemma free (u : Ultrafilter α) (v : Ultrafilter β) (p : α × β → E) :
    FreeTime (tower (Centres u) v) (param p) centre (fun x => step x.1) := by
  intro c _
  apply tower_iff.mpr
  apply tower_iff.mpr
  apply Eventually.of_forall
  intro i
  filter_upwards [tiny_pos,tiny_small one_pos,avoid_limit v (fun r => c (p (i,r)))] with t ht h₁ h
  simpa only [step,centre,param,ite_eq_left (show 0 < t ∧ t ≤ 1 from ⟨ht,h₁.le⟩)] using h

end Tame.Preparation
end STLC3
