/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceGrid

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Positions
open Plan

variable {m B a d : ℕ} {I : List (Label m)} {e : ℕ → ℕ → ℕ} {w : Plan m}

lemma enough_letters (hn : 2 ≤ B) (he : w.letters = tree B I)
    (hw : w.Efficient) (hp : w.Positive) (hc : ¬ w.Covered I) : 2 ≤ I.length := by
  have ho : w.On I := fun j hj => tree_on (he ▸ hj)
  cases I with
  | nil => exact False.elim (hc (covered_empty _))
  | cons j I =>
    cases I with
    | nil =>
      have hlen : 2 ≤ w.length := by
        have h := tree_length B [j]
        rw [← he] at h
        simpa [letters] using (show 2 ≤ w.letters.length from le_trans (by simpa using hn) h)
      exact False.elim (hc (singleton_covered hw hp ho hlen))
    | cons => simp

/-- Only the actual child preceding a designated position is eligible
for descent. This retains the numbering of the entire price list. -/
theorem Aligned.stop (h : Aligned B e a d) (hb : 2 ≤ B*B)
    (hd : I.length = d) (hI : I.Nodup) (he : w.letters = tree (B*B) I)
    (hw : w.Efficient) (hp : w.Positive) (hc : ¬ w.Covered I) :
    ∃ (p z q : Plan m) (J : List (Label m)), w = p ++ z ++ q ∧ J.Sublist I ∧
      Stopped (B*B) J z ∧ Aligned B e (a+p.length) J.length := by
  induction d generalizing I w a with
  | zero => have hh := enough_letters hb he hw hp hc; omega
  | succ d ih =>
    have ho : w.On I := fun j hj => tree_on (he ▸ hj)
    by_cases hall : ∀ (L R : List (Label m)) (j : Label m) (p u q : Plan m),
        cycles (B*B) I = L ++ j :: R → w = p ++ u ++ q →
        p.letters = expand (B*B) I L → u.letters = tree (B*B) (I.erase j) →
        u.Covered (I.erase j)
    · refine ⟨[],w,[],I,by simp,List.Sublist.refl _,⟨he,hI,enough_letters hb he hw hp hc,?_⟩,
        by simpa [hd] using h⟩
      intro L j R hL
      obtain ⟨p,u,v,ρ,t,hz,hp',hu,hv⟩ := split_tree he hL
      have hcov := hall L R j p u ([((j,ρ),t)] ++ v) hL (by simp [hz]) hp' hu
      subst w
      exact ⟨p,u,v,ρ,t,rfl,hp',hu,hv,hcov,hw.positive_designated hp ho hc hcov⟩
    · push Not at hall
      obtain ⟨L,R,j,p,u,q,hL,rfl,hp',hu,hc'⟩ := hall
      have hj : j ∈ I := mem_cycles (n := B*B) (by rw [hL]; simp)
      have hs : ∀ i ∈ L, i ∈ I := fun i hi => mem_cycles (n := B*B)
        (by rw [hL]; exact List.mem_append_left _ hi)
      have hd' : (I.erase j).length = d := by rw [List.length_erase_of_mem hj,hd]; rfl
      have hlen : p.length = L.length * stride B d := by
        simpa only [letters,List.length_map] using
          (congrArg List.length hp').trans (expanded_width B hd hs)
      have hb' : L.length < B*B*(d+1) := by
        have hl' := congrArg List.length hL
        rw [cycles_length,hd,List.length_append,List.length_cons] at hl'
        omega
      have ha : Aligned B e (a+p.length) d := by rw [hlen]; exact h.child hb'
      obtain ⟨p',z,q',J,hz,hJ,hz',ha'⟩ := ih ha hd' (hI.erase j) hu hw.inside
        (pos_append.mp (pos_append.mp hp).1).2 hc'
      exact ⟨p ++ p',z,q' ++ q,J,by simp [hz],hJ.trans List.erase_sublist,hz',
        by simpa [add_assoc] using ha'⟩

/-- Within any one of the B groups, the non-frozen indices all have
the same value. Crossing a group boundary increments the current
index by one. -/
theorem Aligned.group (h : Aligned B e a (d+1)) (hb : 0 < B) (k : ℕ) (hk : d ≤ k) :
    ∃ c : ℕ, ∀ g < B, ∀ x < band B d, e k (a+(g*band B d+x)) =
      c + if k = d then g else 0 := by
  obtain ⟨c,hc⟩ := h k
  refine ⟨c,fun g hg x hx => ?_⟩
  have he : g*band B d+x < width B (d+1) := by
    rw [width_band]
    have hl := Nat.mul_le_mul_right (band B d) hg
    rw [Nat.succ_mul] at hl
    exact (Nat.add_lt_add_left hx _).trans_le hl
  rw [hc _ he]
  rcases hk.eq_or_lt with rfl|hk
  · rw [grid_here,add_comm (g*_ : ℕ),Nat.add_mul_div_right _ _ (band_pos hb _),
      Nat.div_eq_of_lt hx,zero_add,ite_eq_left rfl]
  · rw [grid_off hk,ite_eq_right hk.ne']

end Positions
end STLC3
