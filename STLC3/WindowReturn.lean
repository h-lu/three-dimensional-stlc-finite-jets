/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TravelSlide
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

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}


theorem Outcome.returning (hd : ∀ᶠ i in V, 0 < d i) (h : ∀ᶠ s in tiny,
    Outcome V (slid D s) M (Row.centreD ∘ (slid D s)) ∧
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ i in V, k*d i ≤ (D i).d s) :
    Outcome V D M d := by
  intro δ hδ
  obtain ⟨s,⟨hs,k,hk,hsk⟩,ht⟩ := (h.and (tiny_limit.abs.eventually_lt_const
    (by simpa using half_pos hδ : |(0:ℝ)| < δ/2))).exists
  obtain ⟨C,hC,hc⟩ := hs _ (half_pos hδ)
  refine ⟨C,hC,?_⟩
  intro η τ hη hτ
  obtain ⟨c,hc,h⟩ := hc η τ hη hτ
  refine ⟨c*k,mul_pos hc hk,?_⟩
  filter_upwards [h,hd,hsk] with i hi hp he
  change |s| < δ/2 at ht
  have ht' := hi.rebase (s := s) (R := D i) (show |s|+δ/2 ≤ δ by linarith)
  apply ht'.weaken Set.Subset.rfl _ (by positivity) le_rfl le_rfl
  simp only [Function.comp_apply,Row.centreD,slid,Row.slide_d,add_zero,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hc.le

theorem Prepared.returning (H : Prepared V D)
    (h : ∀ᶠ s in tiny, Window V (slid D s) M (Row.centreD ∘ (slid D s))) :
    Outcome V D M (Row.centreD ∘ D) := by
  have he : ∀ᶠ z in box V ℝ, 1/2*(D z.1).d 0 ≤ (D z.1).d z.2 := by
    filter_upwards [H.height.comparable,H.height.positive H.positive,
      tendsto_fst.eventually H.positive] with z hz hp h₀
    rw [abs_of_pos hp,abs_of_pos (show 0 < view D Row.d (z.1,0) from h₀)] at hz
    rw [one_div,inv_mul_eq_div]
    exact hz.1
  apply Outcome.returning H.positive
  filter_upwards [h,tiny_limit.eventually (box_fixed he)] with s hs he
  exact ⟨hs.outcome,1/2,by norm_num,he⟩

lemma Step.replace {l u : ℝ → ℝ} {k : ℝ} {S : Set Pair} (h : Step R M S η C τ m p q) :
    Step {R with lo := l, hi := u, fee := k} M S η C τ m p q := by
  rcases h with h|⟨w,c,b,f,a,X,y,h⟩
  · exact Or.inl h
  refine Or.inr ⟨w,c,b,f,a,X,y,h.duration,h.scale,h.switch,h.pattern,h.start,h.finish,h.inside,
    h.vertical,h.positive,?_⟩
  intro s hs
  obtain ⟨ht,hx,hv,hr⟩ := h.equation _ hs
  exact ⟨ht,hx,hv,hr⟩

lemma Outcome.replace (l u : β → ℝ → ℝ) (k : β → ℝ) (h : Outcome V D M d) :
    Outcome V (fun i => {D i with lo := l i,hi := u i,fee := k i}) M d := by
  intro δ hδ
  obtain ⟨C,hC,h⟩ := h δ hδ
  refine ⟨C,hC,?_⟩
  intro η τ hη hτ
  obtain ⟨c,hc,h⟩ := h η τ hη hτ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨s,t,p,q,h₁,h₂,h₃⟩ := hi
  exact ⟨s,t,p,q,h₁.replace,h₂.replace,h₃.replace⟩

end Comparison
end STLC3
