/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlanShape

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Positions
open Plan

variable {m n B D a : ℕ} {I : List (Label m)} {w u : Plan m} {d : Fin D}

/-- The prefix length and alphabet identify a stopped node. -/
def Located (B D a : ℕ) (I : List (Label m)) (w : Plan m) :=
  I.Sublist (alphabet m) ∧ Aligned B (grid B D) a I.length ∧
    ∃ p z q : Plan m, w = p ++ z ++ q ∧ p.length = a ∧ Stopped (B*B) I z

def AtDepth (B : ℕ) (d : Fin D) (w : Plan m) :=
  ∃ a I, I.length = d.val+1 ∧ Located B D a I w

lemma Located.of_shape (h : Located B D a I w) (hs : u.shape = w.shape) :
    Located B D a I u := by
  obtain ⟨hI,ha,p,z,q,rfl,hp,hz⟩ := h
  obtain ⟨v,q',rfl,hv,_⟩ := shape_split hs
  obtain ⟨p',z',rfl,hp',hz'⟩ := shape_split hv
  exact ⟨hI,ha,p',z',q',rfl,(shape_length hp').trans hp,hz.of_shape hz'⟩

lemma AtDepth.of_shape (h : AtDepth B d w) (hs : u.shape = w.shape) : AtDepth B d u := by
  obtain ⟨a,I,hi,hl⟩ := h
  exact ⟨a,I,hi,hl.of_shape hs⟩

theorem depth_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n → Label m) (ρ : E → Times n) {t : E → Times n} (ht : AnalyticAt ℝ t 0)
    (B : ℕ) (d : Fin D) : FiniteTest (fun z => AtDepth B d (Times.plan i (ρ z) (t z))) :=
  Times.shape_test i ρ ht (fun _ _ he h => h.of_shape he.symm)

theorem at_depth (hb : 2 ≤ B*B) (hD : (alphabet m).length = D)
    (he : w.letters = tree (B*B) (alphabet m)) (hw : w.Efficient)
    (hp : w.Positive) (hc : ¬ w.Covered (alphabet m)) : ∃ d : Fin D, AtDepth B d w := by
  obtain ⟨p,z,q,I,hw,hI,hs,ha⟩ := (aligned_root B D).stop hb hD (nodup_alphabet m) he hw hp hc
  have hl := hI.length_le
  have hn := hs.size
  rw [zero_add] at ha
  exact ⟨⟨I.length-1,by omega⟩,p.length,I,by dsimp; omega,hI,ha,p,z,q,hw,rfl,hs⟩

variable {X : System m} {r : Axis} {q : State} {l K : ℝ}

lemma Located.size (h : Located B D a I w) :
    2 ≤ I.length ∧ a + width B I.length ≤ w.length := by
  obtain ⟨_,_,p,z,q,rfl,rfl,hs⟩ := h
  have hl : z.length = width B I.length := by
    simpa only [letters,List.length_map] using
      (congrArg List.length hs.labels).trans (tree_size B rfl)
  rw [List.length_append,List.length_append,hl]
  exact ⟨hs.size,Nat.le_add_right _ _⟩

lemma Located.design (h : Located B D a I w)
    (ht : Times.Tested w X r q l K) (hK : 1 ≤ K) :
    ∃ p z v : Plan m, w = p ++ z ++ v ∧ p.length = a ∧ Stopped (B*B) I z ∧
      Design X (v.pull X r (z.finish X (p.finish X q))) (p.finish X q) l K (B*B) I z := by
  obtain ⟨_,_,p,z,v,rfl,hp,hs⟩ := h
  obtain ⟨δ,hδ⟩ := ht.valid
  exact ⟨p,z,v,rfl,hp,hs,ht.paired.stopped_design hδ ht.pos ht.spread
    (zero_lt_one.trans_le hK) hs⟩

end Positions
end STLC3
