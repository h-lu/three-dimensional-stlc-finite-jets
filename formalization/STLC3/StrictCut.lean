/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Conjugate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

/-- The strict order data for the added variable. -/
def StrictCut (K : Base l) (t : α → ℝ) :=
  ∀ ⦃a⦄, K.known a → (∀ᶠ x in l, t x < a x) ∨ (∀ᶠ x in l, a x < t x)

namespace StrictCut

lemma neg (h : StrictCut K t) : StrictCut K (fun x => -t x) := by
  intro a ha
  rcases h (K.neg ha) with he|he
  · exact Or.inr (he.mono fun x hx => by linarith)
  exact Or.inl (he.mono fun x hx => by linarith)

lemma sub (h : StrictCut K t) (ha : K.known a) : StrictCut K (fun x => t x-a x) := by
  intro b hb
  rcases h (K.add ha hb) with he|he
  · exact Or.inl (he.mono fun x hx => by linarith)
  exact Or.inr (he.mono fun x hx => by linarith)

lemma mul (h : StrictCut K t) (ha : K.known a) (hp : ∀ᶠ x in l, 0 < a x) :
    StrictCut K (fun x => a x*t x) := by
  intro b hb
  rcases h (K.div hb ha) with he|he
  · left
    filter_upwards [hp,he] with x hx hy
    rwa [mul_comm,← lt_div_iff₀ hx]
  right
  filter_upwards [hp,he] with x hx hy
  rwa [mul_comm,← div_lt_iff₀ hx]

lemma finite_limit {L : Filter α} [NeBot L] (h : StrictCut K t) (hl : L ≤ l)
    {r : ℝ} (ht : Tendsto t L (𝓝 r)) : Tendsto t l (𝓝 r) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    apply (h (K.const b)).resolve_left
    intro he
    obtain ⟨x,hx,hy⟩ := ((he.filter_mono hl).and (ht.eventually (lt_mem_nhds hb))).exists
    exact hx.not_ge hy.le
  intro b hb
  apply (h (K.const b)).resolve_right
  intro he
  obtain ⟨x,hx,hy⟩ := ((he.filter_mono hl).and (ht.eventually (gt_mem_nhds hb))).exists
  exact hx.not_ge hy.le

lemma either (h : StrictCut K t) (hp : ∀ᶠ x in l, 0 < t x) :
    Extreme l t ∨ ∃ b : ℝ, b ≠ 0 ∧ Tendsto t l (𝓝 b) := by
  let := K.proper
  by_cases hc : ∃ C : ℝ, ∀ᶠ x in l, t x < C
  · obtain ⟨C,hc⟩ := hc
    let u := Ultrafilter.of l
    have hm : Icc 0 C ∈ u.map t :=
      ((hp.and hc).filter_mono (Ultrafilter.of_le l)).mono fun _ hx => ⟨hx.1.le,hx.2.le⟩
    obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
    have ht := h.finite_limit (Ultrafilter.of_le l) hb
    by_cases h₀ : b = 0
    · exact Or.inl (Or.inl (h₀ ▸ ht))
    exact Or.inr ⟨b,h₀,ht⟩
  left
  right
  exact tendsto_atTop.mpr fun C =>
    ((h (K.const C)).resolve_left fun he => hc ⟨C,he⟩).mono fun _ hx => hx.le

lemma scale (h : StrictCut K t) (hp : ∀ᶠ x in l, 0 < t x) :
    NewScale K t ∨ ∃ (s : α → ℝ) (b : ℝ), K.known s ∧ (∀ᶠ x in l, 0 < s x) ∧
      b ≠ 0 ∧ Tendsto (fun x => t x/s x) l (𝓝 b) := by
  by_cases hn : NewScale K t
  · exact Or.inl hn
  unfold NewScale at hn
  obtain ⟨m,⟨_,a,ha,ha',he⟩,hm⟩ := not_forall.mp (fun hh => hn ⟨hp,hh⟩) |>.imp fun _ =>
    not_imp.mp
  have ht := (h.mul ha ha').either ((ha'.and hp).mono fun _ hx => mul_pos hx.1 hx.2)
  obtain ⟨b,hb,hb'⟩ := ht.resolve_left (fun hh => hm
    (hh.congr (he.mono fun _ hx => by simpa using hx.symm)))
  refine Or.inr ⟨_,b,K.inv ha,ha'.mono fun _ hx => inv_pos.mpr hx,hb,hb'.congr' ?_⟩
  exact Eventually.of_forall fun x => by simp [mul_comm]


/-- The two kinds of extension exhaust all strict cuts. -/
theorem extend (h : StrictCut K t) : ∃ L : Base l, L.Contains K ∧ L.known t := by
  by_cases hi : Immediate K t
  · exact hi.extend
  unfold Immediate at hi
  obtain ⟨c,hc,hh⟩ := (not_forall.mp hi).imp fun _ => not_imp.mp
  rcases h hc with he|he
  · have hp : ∀ᶠ x in l, 0 < -(t x - c x) := he.mono fun _ hx => neg_pos.mpr (sub_neg.mpr hx)
    rcases (h.sub hc).neg.scale hp with hn|⟨s,b,hs,hp,hb,ht⟩
    · obtain ⟨L,hl,hg⟩ := hn.extend
      refine ⟨L,hl,L.congr (L.sub (hl hc) hg) (Eventually.of_forall ?_)⟩
      intro x
      simp
    apply False.elim
    refine hh ⟨s,-b,hs,hp,neg_ne_zero.mpr hb,?_⟩
    simpa only [neg_div,neg_neg] using ht.neg
  have hp : ∀ᶠ x in l, 0 < t x - c x := he.mono fun _ hx => sub_pos.mpr hx
  obtain ⟨L,hl,hg⟩ := ((h.sub hc).scale hp).resolve_right hh |>.extend
  exact ⟨L,hl,L.congr (L.add hg (hl hc)) (Eventually.of_forall fun _ => sub_add_cancel _ _)⟩
end StrictCut
end Tame
end STLC3
