/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    (A : f.Scene b α μ R k) (hc : f.Common)


include A hc

lemma obstructions (H : Fan F X) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ Z : Finset ℝ, Z.card ≤ Nat.card (Fan.Tag F X)*4 ∧
      ∀ x ∈ Icc 0 (f.duration s), x ∉ Z →
        ∀ t, (H.test t).test (f.walk s x) ≠ 0 ∧ ContinuousAt (H.test t).test (f.walk s x) := by
  classical
  let _ := Fintype.ofFinite (Fan.Tag F X)
  have h₁ := eventually_all.mpr fun t =>
    A.four_crossings hc (H.test t).level (H.test t).regular
  have h₂ := eventually_all.mpr fun t =>
    f.walk_small ((H.test t).level.analytic.eventually_analyticAt)
  filter_upwards [h₁,h₂] with s hs he
  choose Z hz hZ using hs
  refine ⟨Finset.univ.biUnion Z,?_,fun x hx hn t =>
    ⟨fun hh => hn (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hZ t x hx hh⟩),
     (he t x).continuousAt⟩⟩
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun t _ => hz t)

include h in
theorem uninterrupted (H : Fan F X)
    (hb : (Nat.card (Fan.Tag F X)*4+1)*(M+1) ≤ B) :
    ∃ l, 0 < l ∧ l+M ≤ B ∧ ∀ᶠ s in tiny, H.Good (h.track s l (l+M)) := by
  have hh : ∀ᶠ s in tiny, ∃ l : Fin (B+1),
      0 < l.val ∧ l.val+M ≤ B ∧ H.Good (h.track s l.val (l.val+M)) := by
    apply Eventually.filter_mono tiny_le
    filter_upwards [obstructions A hc H,f.dur_nonneg,f.live_iff] with s hs ht hl
    obtain ⟨Z,hz,hZ⟩ := hs
    obtain ⟨l,hp,hr,he⟩ := h.window ht hl Z hz hb
    refine ⟨⟨l,by omega⟩,hp,hr,?_⟩
    rintro t _ ⟨x,hx,rfl⟩
    exact hZ x (h.time_subset ht hr hx) (he x hx) t
  obtain ⟨l,hl⟩ := pick_fixed hh
  obtain ⟨_,hp,hr,_⟩ := hl.exists
  exact ⟨l.val,hp,hr,hl.mono fun _ h => h.2.2⟩

end Node
end Hierarchy.Family
end STLC3
