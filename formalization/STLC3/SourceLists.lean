/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SourceComparison
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {F : Frame} {R : ℝ} {S U : ℝ → Set State}

def Initial (S : ℝ → Set State) := ∀ᶠ t in 𝓝[>] (0:ℝ), IsCompact (S t) ∧ 0 ∈ S t

lemma Initial.union (h : Initial S) (h' : Initial U) : Initial (fun t => S t ∪ U t) := by
  filter_upwards [h,h'] with t ht ht'
  exact ⟨ht.1.union ht'.1,Or.inl ht.2⟩

theorem Front.lists {L : State →L[ℝ] ℝ} (h : X.Front L R S) (hi : Initial S) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ M : Layout m, (∀ i ∈ M, 1 ≤ i.2) →
      ∃ A : PriceData X, A.S = S T ×ˢ {0} ∧ A.T = T ∧ A.L = M := by
  obtain ⟨δ,hδ⟩ := chart_exists X.region
  obtain ⟨C,hc,he⟩ := h.budget
  have hm := add_pos hc X.region.Mpos
  filter_upwards [hi,he,Ioo_mem_nhdsGT hδ.pos,Ioo_mem_nhdsGT (div_pos hδ.pos hm)]
    with T ht hb hp hs M hM
  refine ⟨⟨X.region,δ,hδ,S T ×ˢ {0},M,T,ht.1.prod isCompact_singleton,
    ⟨ht.2,rfl⟩,?_,hM,hp.1,hp.2.le,?_⟩,rfl,rfl,rfl⟩
  · rintro ⟨s,r⟩ ⟨_,hr⟩
    exact (show r = 0 from hr).ge
  intro s h
  linarith only [(hb _ h.1).1,(lt_div_iff₀ hm).mp hs.2]
end System

namespace Positions
open STLC3.System

variable {m n : ℕ} {X : System m} {F : Frame} {R H : ℝ} {S U : ℝ → Set State} {b : ℝ≥0}

/-- A single budget works for all admissible prices on the prescribed lists,
with two compact families of initial points. -/
theorem forced_front (h : X.Front F.Z R S) (h' : X.opposite.Front (-F.Z) H U)
    (hi : Initial S) (hi' : Initial U) (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hst : X.STLC) (hb : 0 < b) (hn : 2 ≤ n) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ (L M : Layout m) (K : ℝ), 1 ≤ K →
      L.map Prod.fst = tree n (alphabet m) → M.map Prod.fst = tree n (alphabet m) →
      (∀ i ∈ L, 1 ≤ i.2) → (∀ i ∈ M, 1 ≤ i.2) → L.Spread K → M.Spread K →
      ∃ (A : PriceData X) (B : PriceData X.opposite), A.S = S T ×ˢ {0} ∧ B.S = U T ×ˢ {0} ∧
        A.T = T ∧ B.T = T ∧ A.L = L ∧ B.L = M ∧ F.Separated A B b (b/2) ∧
        ((∃ a, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F A b (b/2) K n (F.gap A B b) a ε) ∨
         (∃ a, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F.flip B b (b/2) K n (F.gap A B b) a ε)) := by
  filter_upwards [h.lists hi,h'.lists hi',h.separation h' ho hX hf hb (tree n (alphabet m)).length]
    with T hA hB hs L M K hK hL hM hl hm h₁ h₂
  obtain ⟨A,ha,hT,rfl⟩ := hA L hl
  obtain ⟨B,hb',hT',rfl⟩ := hB M hm
  have hg := hs A B ha.subset hb'.subset hT.le hT'.le (by rw [← hL,List.length_map])
    (by rw [← hM,List.length_map])
  exact ⟨A,B,ha,hb',hT,hT',rfl,rfl,hg,forced hg (half_pos (show 0 < (b:ℝ) from hb))
    hb hst hn hL hM h₁ h₂ hK⟩
end Positions
end STLC3
