/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Repeat
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {w v u z : Plan m} {I : List (Label m)}

namespace Plan

def On (w : Plan m) (I : List (Label m)) := ∀ a ∈ w.letters, a ∈ I

def Covered (w : Plan m) (I : List (Label m)) :=
  ∃ p q : Plan m, w = p ++ q ∧ q.Idle ∧ ∀ a ∈ I, a ∈ q.letters

lemma covered_empty (w : Plan m) : w.Covered [] :=
  ⟨w,[],by simp,idle_nil,by simp⟩

lemma Covered.prefix (hu : u.Covered I) (w : Plan m) : Covered (w ++ u) I := by
  obtain ⟨p,q,rfl,hq,hh⟩ := hu
  exact ⟨w ++ p,q,by simp,hq,hh⟩

lemma Covered.suffix (hu : u.Covered I) (hv : v.Idle) : Covered (u ++ v) I := by
  obtain ⟨p,q,rfl,hq,hh⟩ := hu
  exact ⟨p,q ++ v,by simp,idle_append.mpr ⟨hq,hv⟩,fun a ha => by simp [hh _ ha]⟩

lemma Covered.designated {a : Label m} {ρ : ℝ}
    (hu : u.Covered (I.erase a)) : Covered (u ++ [((a,ρ),0)]) I := by
  obtain ⟨p,q,rfl,hq,hh⟩ := hu
  refine ⟨p,q ++ [((a,ρ),0)],by simp,by simp [hq],?_⟩
  intro j hj
  by_cases he : j = a
  · simp [he]
  · simp [hh _ ((List.mem_erase_of_ne he).mpr hj)]

lemma Positive.first_live (hw : w.Positive) (hn : ¬ w.Idle) :
    ∃ (u v : Plan m) (i : Label m × ℝ) (r : ℝ), w = u ++ (i,r) :: v ∧ u.Idle ∧ 0 < r := by
  induction w with
  | nil => exact False.elim (hn idle_nil)
  | cons y w ih =>
    obtain ⟨i,t⟩ := y
    obtain ⟨ht,hw⟩ := pos_cons.mp hw
    change 0 ≤ t at ht
    rcases ht.eq_or_lt with he|hp
    · obtain ⟨u,v,j,r,rfl,hu,hr⟩ := ih hw (fun h => hn (idle_cons.mpr ⟨he.symm,h⟩))
      exact ⟨(i,t)::u,v,j,r,rfl,idle_cons.mpr ⟨he.symm,hu⟩,hr⟩
    · exact ⟨[],w,i,t,rfl,idle_nil,hp⟩

/-- Inside a node, once an idle suffix has covered the alphabet, no
later position can be live. -/
lemma Efficient.covered (h : Efficient (w ++ v)) (hp : Positive (w ++ v))
    (ho : On (w ++ v) I) (hc : w.Covered I) : Covered (w ++ v) I := by
  by_cases hv : v.Idle
  · exact hc.suffix hv
  obtain ⟨p,q,rfl,hq,hh⟩ := hc
  obtain ⟨u,v,j,r,rfl,hu,hr⟩ := (pos_append.mp hp).2.first_live hv
  have hj : j.1 ∈ I := ho _ (by simp)
  have he : Efficient (p ++ ((q ++ u) ++ (j,r) :: v)) := by simpa using h
  exact False.elim (he.excludes (idle_append.mpr ⟨hq,hu⟩) hr (by simp [hh _ hj]))

lemma Efficient.positive_designated {p q : Plan m} {a : Label m} {ρ t : ℝ}
    (h : Efficient (p ++ (w ++ [((a,ρ),t)]) ++ q))
    (hp : Positive (p ++ (w ++ [((a,ρ),t)]) ++ q))
    (ho : On (p ++ (w ++ [((a,ρ),t)]) ++ q) I)
    (hc : ¬ Covered (p ++ (w ++ [((a,ρ),t)]) ++ q) I)
    (hw : w.Covered (I.erase a)) : 0 < t := by
  have ht : 0 ≤ t := (pos_cons.mp (pos_append.mp (pos_append.mp (pos_append.mp hp).1).2).2).1
  refine ht.lt_of_ne ?_
  intro he
  subst t
  exact hc (h.covered hp ho (hw.designated.prefix p))

end Plan

namespace Frame.Violation
variable {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
  {l k ε : ℝ} {x : Plane} {s : State × ℝ} {a : Label m} {g : ℝ → Plane → ℝ}

theorem uncovered (h : F.Violation D g b a ε l x)
    (hk : 0 < k) (he : F.Moderate D b k ε) (hz : D.value F b l 0 = 0)
    (hc : SmallCost F D b x l k ε s w) (ha : a ∈ I) : ¬ w.Covered I := by
  rintro ⟨p,q,rfl,hq,hh⟩
  exact h.no_idle_suffix hk he hz hc hq (hh _ ha)

end Frame.Violation
end STLC3
