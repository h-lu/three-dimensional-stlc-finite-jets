/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrontWord
public import STLC3.OriginGap
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {F : Frame} {R : ℝ} {S U : ℝ → Set State}

theorem Front.schedules (h : X.Front F.Z R S) {H : ℝ} (h' : X.opposite.Front (-F.Z) H U)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S t, ∀ y ∈ U t, ∀ w v : Schedule m,
      w.length ≤ N → v.length ≤ N → w.Positive () → v.Positive () →
      w.time () ≤ t → v.time () ≤ t →
      F.gain a (X.run w () x) (X.opposite.run v () y) ≤ 0 := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n ∈ Finset.range (N+1), ∀ k ∈ Finset.range (N+1),
      ∀ (i : Fin n → Label m) (j : Fin k → Label m),
      ∀ p ∈ Front.image S (slotTest i) (fun z => X.run (slots i) z.1 z.2) t,
      ∀ q ∈ Front.image U (slotTest j) (fun z => X.opposite.run (slots j) z.1 z.2) t,
      F.gain a p q ≤ 0 := by
    refine (eventually_all_finset _).mpr (fun n _ => (eventually_all_finset _).mpr
      (fun k _ => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_))
    exact (h.word i).compare (h'.word j) ho hX hf ha
  filter_upwards [hh] with t ht x hx y hy w v hw hv hp hq hs hu
  obtain ⟨i,s,he⟩ := slots_rep w
  obtain ⟨j,u,he'⟩ := slots_rep v
  rw [← he] at hp hs ⊢
  rw [← he'] at hq hu ⊢
  rw [Word.time_pull] at hs hu
  rw [Word.positive_pull] at hp hq
  rw [System.run_pull,System.run_pull]
  exact ht _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))
    _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hv)) i j
    _ ⟨(s,x),hx,⟨hp,hs⟩,rfl⟩ _ ⟨(u,y),hy,⟨hq,hu⟩,rfl⟩

/-- The case of the gap estimate with arbitrary real sources and no
artificial cut weight. The budget threshold precedes both price lists. -/
theorem Front.separation (h : X.Front F.Z R S) {H : ℝ} (h' : X.opposite.Front (-F.Z) H U)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    {b : ℝ≥0} (hb : 0 < b) (N : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (A : PriceData X) (B : PriceData X.opposite),
      A.S ⊆ S t ×ˢ {0} → B.S ⊆ U t ×ˢ {0} → A.T ≤ t → B.T ≤ t → A.L.length ≤ N → B.L.length ≤ N →
        F.Separated A B b (b/2) := by
  have hb' : 0 < (b:ℝ) := hb
  filter_upwards [h.schedules h' ho hX hf (half_pos hb') N] with t ht A B hA hB hT hS hN hM
  rintro x p ⟨s,hs,w,hw,hp,hwT,rfl⟩ q ⟨r,hr,v,hv,hq,hvT,rfl⟩
  rw [← hw] at hN
  rw [← hv] at hM
  simp only [Plan.layout,List.length_map] at hN hM
  have hg := ht s.1 (hA hs).1 r.1 (hB hr).1 w.schedule v.schedule
    (by simpa [Plan.schedule] using hN) (by simpa [Plan.schedule] using hM)
    hp hq (hwT.trans hT) (hvT.trans hS)
  have hd := F.projected_dist (X.run w.schedule () s.1) (X.opposite.run v.schedule () r.1) x
  unfold Frame.gain at hg
  have hs' : s.2 = 0 := (hA hs).2
  have hr' : r.2 = 0 := (hB hr).2
  simp only [Frame.planeDist,Plan.record,Plan.finish,hs',hr',add_zero]
  linarith [mul_le_mul_of_nonneg_left hd (half_pos hb').le]

end System
end STLC3
