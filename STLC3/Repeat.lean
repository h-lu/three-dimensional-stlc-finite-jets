/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Idle
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
  {l K k ε : ℝ} {x : Plane} {L : Plane →L[ℝ] ℝ} {s : State × ℝ} {w u v z : Plan m}
  {i j : Label m × ℝ} {t r : ℝ} {a : Label m}

namespace Layout

def Spread (M : Layout m) (K : ℝ) := M.Pairwise (fun a b => K * a.2 < b.2)

lemma Spread.lt (h : Spread (Plan.layout (w ++ (i,t) :: (u ++ (j,r) :: v))) K) :
    K*i.2 < j.2 := by
  simp only [Plan.layout,List.map_append,List.map_cons,Spread] at h
  have hh := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1
  exact hh _ (List.mem_append_right _ (List.mem_cons_self ..))

end Layout

namespace Plan

def letters (w : Plan m) := w.map (fun a => a.1.1)

@[simp] lemma letters_cons {y : (Label m × ℝ) × ℝ} :
    letters (y :: w) = y.1.1 :: w.letters := rfl

@[simp] lemma letters_append : letters (w ++ v) = w.letters ++ v.letters := by simp [letters]

@[simp] lemma letters_nil : letters ([] : Plan m) = [] := rfl

lemma split_letter (h : a ∈ w.letters) :
    ∃ (p q : Plan m) (i : Label m × ℝ) (t : ℝ), w = p ++ (i,t) :: q ∧ i.1 = a := by
  obtain ⟨⟨i,t⟩,hi,he⟩ := List.mem_map.mp h
  obtain ⟨p,q,he'⟩ := List.append_of_mem hi
  exact ⟨p,q,i,t,he',he⟩

/-- No letter of a position immediately preceding a string of empty
positions can be the next actual letter. The first position may be empty. -/
def Efficient (z : Plan m) : Prop :=
  ∀ ⦃w u v : Plan m⦄ ⦃i j : Label m × ℝ⦄ ⦃t r : ℝ⦄,
    z = w ++ (i,t) :: (u ++ (j,r) :: v) → u.Idle → 0 < r → i.1 ≠ j.1

lemma Efficient.inside (h : Efficient (w ++ u ++ v)) : u.Efficient := by
  intro p q r i j t t' he hq ht
  apply h (w := w ++ p) (u := q) (v := r ++ v) (i := i) (j := j) (t := t) (r := t') _ hq ht
  simp [he]

lemma Efficient.excludes (h : Efficient (w ++ (u ++ (j,r) :: v))) (hu : u.Idle)
    (hr : 0 < r) : j.1 ∉ u.letters := by
  intro hj
  obtain ⟨p,q,i,t,he,hi⟩ := split_letter hj
  rw [he] at hu
  exact h (w := w ++ p) (u := q) (v := v) (i := i) (j := j) (t := t) (r := r)
    (by simp [he]) (idle_cons.mp (idle_append.mp hu).2).2 hr hi

end Plan

namespace PriceData.Optimal

theorem efficient (h : D.Optimal F b l x s z) (hd : HasFDerivAt (D.value F b l) L x)
    (ht : z.time < D.T) (hl : 0 < l) (hs : D.L.Spread K) (hK : 1 ≤ K) :
    z.Efficient := by
  intro w u v i j t r he hu hr hi
  subst z
  have hp := h.after_idle hd ht hu
  rw [← h.layout] at hs
  have hh := hs.lt
  have h₁ := h.price_factor
  have hij : i.2 < j.2 :=
    (le_mul_of_one_le_left (zero_le_one.trans h₁) hK).trans_lt hh
  have he' : w ++ (i,t) :: (u ++ (j,r) :: v) =
      w ++ [(i,t)] ++ u ++ (j,r) :: v := by simp
  rw [he'] at h ht
  have hj := (h.at_start hd ht).2 hr
  rw [hi,hj] at hp
  exact (neg_lt_neg (mul_lt_mul_of_pos_left hij hl)).not_ge hp

end PriceData.Optimal

namespace Frame.Violation
variable {g : ℝ → Plane → ℝ}

theorem no_idle_suffix (h : F.Violation D g b a ε l x)
    (hk : 0 < k) (he : F.Moderate D b k ε) (hz : D.value F b l 0 = 0)
    (hc : SmallCost F D b x l k ε s (w ++ u)) (hu : u.Idle) :
    a ∉ u.letters := by
  intro ha
  obtain ⟨p,q,i,t,rfl,rfl⟩ := Plan.split_letter ha
  have ht := hc.time.trans_le he.2.1
  have hi : i ∈ D.L := by
    rw [← hc.optimal.layout]
    simp [Plan.layout]
  have hbad := h.terminal hk he hz hc i hi
  have hopt := hc.optimal
  have he' : w ++ (p ++ (i,t) :: q) = (w ++ p) ++ (i,t) :: (q ++ []) := by simp
  rw [he'] at ht hopt hbad
  have h₁ := hopt.after_idle h.deriv.hasFDerivAt ht
    (Plan.idle_cons.mp (Plan.idle_append.mp hu).2).2
  simp only [Plan.atCut,Plan.pull_nil,List.append_assoc,List.singleton_append,List.append_nil]
    at h₁ hbad
  exact hbad.not_ge h₁

end Frame.Violation
end STLC3
