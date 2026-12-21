/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Tree

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Positions

open Plan
variable {m : ℕ} {w : Plan m} {n : ℕ} {a : Label m} {I : List (Label m)}

lemma singleton_covered (hw : w.Efficient) (hp : w.Positive) (ho : w.On [a])
    (hs : 2 ≤ w.length) : w.Covered [a] := by
  obtain _|⟨⟨i,t⟩,_|⟨⟨j,r⟩,v⟩⟩ := w
  · simp at hs
  · simp at hs
  have hi : i.1 = a := List.mem_singleton.mp (ho _ (by simp))
  have hj : j.1 = a := List.mem_singleton.mp (ho _ (by simp))
  have hr : r = 0 := by
    have hn : 0 ≤ r := (pos_cons.mp (pos_cons.mp hp).2).1
    exact (hn.eq_or_lt.resolve_right (fun h =>
      hw (w := []) (u := []) (v := v) (i := i) (j := j) (t := t) (r := r)
        rfl idle_nil h (hi.trans hj.symm))).symm
  exact hw.covered (w := [(i,t),(j,r)]) (v := v) hp ho
    ⟨[(i,t)],[(j,r)],rfl,by simp [hr],by simp [hj]⟩

/-- Every child has a suffix of empty positions containing the remaining
letters. Each designated position is live. The splitting retains the
exact order and length of the two adjacent parts. -/
structure Stopped (n : ℕ) (I : List (Label m)) (w : Plan m) : Prop where
  labels : w.letters = tree n I
  distinct : I.Nodup
  size : 2 ≤ I.length
  mark : ∀ L a R, cycles n I = L ++ a :: R →
    ∃ (p u v : Plan m) (ρ t : ℝ), w = p ++ (u ++ [((a,ρ),t)]) ++ v ∧
      p.letters = expand n I L ∧ u.letters = tree n (I.erase a) ∧
      v.letters = expand n I R ∧ u.Covered (I.erase a) ∧ 0 < t

/-- Descent on *alphabet size*, not on the pattern of positive times.
In particular no bound on the number of live child positions is required. -/
theorem stop (hn : 2 ≤ n) (hI : I.Nodup) (he : w.letters = tree n I)
    (hw : w.Efficient) (hp : w.Positive) (hc : ¬ w.Covered I) :
    ∃ (p z q : Plan m) (J : List (Label m)), w = p ++ z ++ q ∧
      J.Sublist I ∧ Stopped n J z := by
  suffices ∀ d : ℕ, ∀ (I : List (Label m)) (w : Plan m), I.length ≤ d →
      I.Nodup → w.letters = tree n I → w.Efficient → w.Positive → ¬ w.Covered I →
      ∃ (p z q : Plan m) (J : List (Label m)), w = p ++ z ++ q ∧
        J.Sublist I ∧ Stopped n J z from this I.length I w le_rfl hI he hw hp hc
  clear hI he hw hp hc
  intro d
  induction d with
  | zero =>
    intro I w hd _ _ _ _ hc
    have hI : I = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    subst I
    exact False.elim (hc (covered_empty _))
  | succ d ih =>
    intro I w hd hI he hw hp hc
    have ho : w.On I := by
      intro a ha
      rw [he] at ha
      exact tree_on ha
    have hsize : 2 ≤ I.length := by
      cases I with
      | nil => exact False.elim (hc (covered_empty _))
      | cons a I =>
        cases I with
        | nil =>
          have hlen : 2 ≤ w.length := by
            have h := tree_length n [a]
            rw [← he] at h
            simpa [letters] using (show 2 ≤ w.letters.length from
              le_trans (by simpa using hn) h)
          exact False.elim (hc (singleton_covered hw hp ho hlen))
        | cons b I => simp
    by_cases hall : ∀ (p u q : Plan m) (a : Label m), a ∈ I →
        w = p ++ u ++ q → u.letters = tree n (I.erase a) → u.Covered (I.erase a)
    · refine ⟨[],w,[],I,by simp,List.Sublist.refl _,he,hI,hsize,?_⟩
      intro L a R hL
      obtain ⟨p,u,v,ρ,t,hz,hp',hu,hv⟩ := split_tree he hL
      have ha : a ∈ I := mem_cycles (n := n) (by rw [hL]; simp)
      have hcov := hall p u ([((a,ρ),t)] ++ v) a ha (by simp [hz]) hu
      subst w
      exact ⟨p,u,v,ρ,t,rfl,hp',hu,hv,hcov,hw.positive_designated hp ho hc hcov⟩
    · push Not at hall
      obtain ⟨p,u,q,a,ha,rfl,hu,hc'⟩ := hall
      have hd' : (I.erase a).length ≤ d := by
        rw [List.length_erase_of_mem ha]
        omega
      obtain ⟨p',z,q',J,hz,hJ,hs⟩ := ih (I.erase a) u hd' (hI.erase a) hu hw.inside
        (pos_append.mp (pos_append.mp hp).1).2 hc'
      exact ⟨p ++ p',z,q' ++ q,J,by simp [hz],hJ.trans List.erase_sublist,hs⟩

end Positions
end STLC3
