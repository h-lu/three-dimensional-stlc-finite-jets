/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}


lemma turn_opposed (hi : 0 < turn rev (X.speed L i)) (hj : turn rev (X.speed L j) < 0) :
    Transit.Opposed X L i j := by
  cases rev
  · exact .inr ⟨hi,hj⟩
  exact .inl ⟨neg_pos.mp hi,neg_neg_iff_pos.mp hj⟩

namespace Directed

variable (h : Directed X L i P t k n rev p' q')

include h

lemma rising (hp : Node p') (hq : Node q')
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), L (p' y) < L (q' y)) :
    0 < turn rev (X.speed L i) := by
  obtain ⟨_,_,hh⟩ := h.bound hp.small hq.small
  obtain ⟨_,⟨hm,_⟩,hv⟩ := (hh.and he).exists
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hm (sub_pos.mpr hv)) h.moves.symm

lemma falling (hp : Node p') (hq : Node q')
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), L (q' y) < L (p' y)) :
    turn rev (X.speed L i) < 0 := by
  obtain ⟨_,_,hh⟩ := h.bound hp.small hq.small
  obtain ⟨_,⟨hm,_⟩,hv⟩ := (hh.and he).exists
  exact lt_of_le_of_ne (nonpos_of_mul_nonneg_right hm (sub_neg.mpr hv)) h.moves

end Directed

lemma Level.grows (hu : Level L p' β A) (hv : Level L q' β B') (hh : A < B') :
    ∀ᶠ y in 𝓝[>] (0:ℝ), L (p' y) < L (q' y) := by
  have ht := (show Rate _ _ _ from hu).eventually_lt
    (show Rate _ _ _ from hv) hh
  filter_upwards [ht,self_mem_nhdsWithin] with y he hy
  exact (div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos hy β)).mp he

namespace Edge

variable (h : Edge X (T F a) P t k n rev G p' q')

include h

lemma moving (ht : Tangent F a id p') (hG : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y)
    (hg : Rate G β d) (hu : Level (T F a) p' β A) (hv : Level (T F a) q' β B')
    (hne : A ≠ B') : ∃ i, Directed X (T F a) i P t k n rev p' q' := by
  rcases h with hs|hi
  · exact (hne (hu.equal hv ((hs.distance ht hG).2.adjust hG hg))).elim
  exact hi

lemma up (hp : Node p') (hq : Node q') (ht : Tangent F a id p')
    (hG : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y)
    (hg : Rate G β d) (hu : Level (T F a) p' β A) (hv : Level (T F a) q' β B')
    (hh : A < B') :
    ∃ i, 0 < turn rev (X.speed (T F a) i) ∧ Sweep X F a i P t k n β A B' := by
  obtain ⟨i,hi⟩ := h.moving ht hG hg hu hv hh.ne
  have hc := extent_of_limits (L := T F a) (p' := p') (q' := q') (β := β) hu hv
  rw [min_eq_left hh.le,max_eq_right hh.le] at hc
  exact ⟨i,hi.rising hp hq (hu.grows hv hh),hi.sweep rfl hp.small hq.small ht hp.known hc⟩

lemma down (hp : Node p') (hq : Node q') (ht : Tangent F a id p')
    (hG : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y)
    (hg : Rate G β d) (hu : Level (T F a) p' β A) (hv : Level (T F a) q' β B')
    (hh : B' < A) :
    ∃ i, turn rev (X.speed (T F a) i) < 0 ∧ Sweep X F a i P t k n β B' A := by
  obtain ⟨i,hi⟩ := h.moving ht hG hg hu hv hh.ne'
  have hc := extent_of_limits (L := T F a) (p' := p') (q' := q') (β := β) hu hv
  rw [min_eq_right hh.le,max_eq_left hh.le] at hc
  exact ⟨i,hi.falling hp hq (hv.grows hu hh),hi.sweep rfl hp.small hq.small ht hp.known hc⟩

end Edge

lemma exit_edge {R : ℕ → Prop} {j N : ℕ} (hj : j ≤ N) (h : R j) (he : ¬R N) :
    ∃ i < N, R i ∧ ¬R (i+1) := by
  classical
  induction N with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; exact (he h).elim
  | succ N ih =>
    by_cases hh : R N
    · exact ⟨N,Nat.lt_succ_self _,hh,he⟩
    have hne : j ≠ N+1 := fun h' => he (h' ▸ h)
    obtain ⟨i,hi,h₁,h₂⟩ := ih (by omega) hh
    exact ⟨i,by omega,h₁,h₂⟩

lemma both_edges {R : ℕ → Prop} {j N : ℕ} (hj : j ≤ N) (h : R j) (hs : ¬R 0) (he : ¬R N) :
    (∃ i < N, ¬R i ∧ R (i+1)) ∧ ∃ i < N, R i ∧ ¬R (i+1) := by
  classical
  obtain ⟨i,hi,hi',hh⟩ := exit_edge (R := fun u => ¬R u) (Nat.zero_le j) hs (not_not.mpr h)
  exact ⟨⟨i,hi.trans_le hj,hi',not_not.mp hh⟩,exit_edge hj h he⟩


end Cut
end System
end STLC3
