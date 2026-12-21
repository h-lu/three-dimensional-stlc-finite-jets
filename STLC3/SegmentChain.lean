/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {κ : Type} {n : ℕ} {R : Type} [LinearOrder R] [Zero R] [One R] [ZeroLEOneClass R]

namespace Place
variable {x y z w : Place n R} {i j k : Fin n} {l : Fin n → κ}

lemma next_inside (h : x.slot < y.slot) :
    ∃ j : Fin n, x.slot.val+1 = j.val ∧ enter j ≤ y := by
  let j : Fin n := ⟨x.slot.val+1,by omega⟩
  have he : x.slot.val+1 = j.val := rfl
  have hj : j ≤ y.slot := by omega
  refine ⟨j,he,?_⟩
  rcases hj.eq_or_lt with he|he
  · rw [he]; exact left y
  exact le_iff.mpr (.inl he)

lemma single (hl : Reduced l) (h : x ≤ y) :
    Single (tag l) x y ↔ x.slot = y.slot := by
  refine ⟨fun e => ?_,fun e z hz => congrArg l (same hz e)⟩
  by_contra hn
  obtain ⟨j,hj,he⟩ := next_inside ((mono h).lt_of_ne hn)
  have ht : x ≤ enter j := le_iff.mpr (.inl (show x.slot.val < j.val from hj.le))
  exact hl _ _ hj (e (enter j) ⟨ht,he⟩).symm

/-- A finite induction across closed intervals and their doubled
switches, retaining the initial interval in both step hypotheses. -/
lemma pieces (h : x ≤ y) (P : Place n R → Place n R → Prop)
    (segment : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b → a.slot = b.slot → P a b)
    (gap : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, Jump a b → P a b)
    (join : ∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c) :
    P x y := by
  have step (m : ℕ) : ∀ a ∈ Icc x y, y.slot.val ≤ a.slot.val+m → P a y := by
    induction m with
    | zero =>
      intro a ha hm
      exact segment a ha y (right_mem_Icc.mpr h) ha.2
        (le_antisymm (mono ha.2) (show y.slot.val ≤ a.slot.val from hm))
    | succ m ih =>
      intro a ha hm
      rcases (mono ha.2).eq_or_lt with he|he
      · exact segment a ha y (right_mem_Icc.mpr h) ha.2 he
      obtain ⟨j,hj,hb⟩ := next_inside he
      have hjump : Jump (leave (R := R) a.slot) (enter j) := Place.step hj
      have h₁ := a.right
      have h₂ := hjump.lt.le
      have hc : leave a.slot ∈ Icc x y := ⟨ha.1.trans h₁,h₂.trans hb⟩
      have hd : enter j ∈ Icc x y := ⟨hc.1.trans h₂,hb⟩
      exact join _ _ _ h₁ hc.2 (segment _ ha _ hc h₁ rfl)
        (join _ _ _ h₂ hb (gap _ hc _ hd hjump) (ih _ hd (by rw [slot_enter]; omega)))
  exact step n x (left_mem_Icc.mpr h) (by omega)

lemma chained (hl : Reduced l) : Chained (tag (R := R) l) :=
  fun _ _ h P seg gap join => pieces h P
    (fun a ha b hb hab he => seg a ha b hb hab ((single hl hab).mpr he))
    (fun a ha b hb he => gap a ha b hb (he.switch hl)) join


lemma peaks {D : Type} [LinearOrder D] (f : Place n R → D)
    (seg : ∀ a b, a ≤ b → a.slot = b.slot →
      ∃ u ∈ Icc a b, ∀ z ∈ Icc a b, f z ≤ f u) : Peaks univ f := by
  intro a _ b _ hab
  have combine (x y z w p : Place n R) (hp : p ∈ Icc x z)
      (h₁ : ∀ t ∈ Icc x y, f t ≤ f p) (h₂ : ∀ t ∈ Icc w z, f t ≤ f p)
      (hg : ∀ t, y < t → t < w → False) :
      ∃ u ∈ Icc x z, ∀ t ∈ Icc x z, f t ≤ f u := by
    refine ⟨p,hp,fun t ht => ?_⟩
    rcases le_or_gt t y with h|h
    · exact h₁ t ⟨ht.1,h⟩
    exact h₂ t ⟨le_of_not_gt (hg t h),ht.2⟩
  refine pieces hab (fun x y => ∃ u ∈ Icc x y, ∀ t ∈ Icc x y, f t ≤ f u)
    (fun _ _ _ _ h he => seg _ _ h he) ?_ ?_
  · intro x _ y _ h
    have hg (t : Place n R) (h₁ : x < t) (h₂ : t < y) : False := by
      have ht := mono h₁.le
      have hu := mono h₂.le
      have he := h.1
      by_cases hn : x.slot = t.slot
      · have hp := ((lt_iff.mp h₁).resolve_left (not_lt.mpr hn.ge)).2
        rw [h.2.1] at hp
        exact t.mem.2.not_gt hp
      have hm : t.slot = y.slot := by omega
      have hp := ((lt_iff.mp h₂).resolve_left (not_lt.mpr hm.ge)).2
      rw [h.2.2] at hp
      exact t.mem.1.not_gt hp
    rcases le_total (f x) (f y) with hf|hf
    · exact combine x x y y y (right_mem_Icc.mpr h.lt.le)
        (by simpa using hf) (by simp) hg
    exact combine x x y y x (left_mem_Icc.mpr h.lt.le)
      (by simp) (by simpa using hf) hg
  rintro x y z h₁ h₂ ⟨u,hu,h₃⟩ ⟨v,hv,h₄⟩
  rcases le_total (f u) (f v) with he|he
  · exact combine x y z y v (Icc_subset_Icc h₁ le_rfl hv)
      (fun t ht => (h₃ _ ht).trans he) h₄ (fun _ h => h.not_gt)
  exact combine x y z y u (Icc_subset_Icc le_rfl h₂ hu) h₃
    (fun t ht => (h₄ _ ht).trans he) (fun _ h => h.not_gt)

end Place
end IntervalChain
end STLC3
