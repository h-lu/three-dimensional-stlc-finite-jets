/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayProfiles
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {k : ℚ} {η δ γ D : ℝ} {W : ℝ → ℝ}

/-- Cost of two unequal initial heights and cost of a prefix with
the same height on both ends. The last two bounds retain the
actual duration factor, also for a zero source radius. -/
structure Charges (A : Study) (f g W : ℝ → ℝ) (c C δ : ℝ) : Prop where
  gap : ∀ p ∈ Icc 0 δ, ∀ q ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ,
    A.value t p q (f p) (g q) ≤ -(c*(W p + W q))
  prefix_left : ∀ p ∈ Icc 0 δ, ∀ q ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ,
    A.gainAt f t p q ≤ C*t*W p
  prefix_right : ∀ p ∈ Icc 0 δ, ∀ q ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ,
    A.gainAt g t p q ≤ C*t*W q

structure Lifts (A : Study) where
  upper : ℝ → ℝ
  lower : ℝ → ℝ
  weight : ℝ → ℝ
  c : ℝ
  C : ℝ
  δ : ℝ
  top : InitialHeight upper
  bottom : InitialHeight lower
  power : weight = (fun _ => 0) ∨ ∃ k : ℚ, 1 < k ∧ weight = fun r => r^(k:ℝ)
  pos : 0 < c
  coeff : 0 < C
  rad : 0 < δ
  charges : A.Charges upper lower weight c C δ

lemma InitialHeight.neg (h : InitialHeight f) : InitialHeight (fun r => -f r) :=
  ⟨h.1.neg,by simpa only [neg_div,neg_zero] using h.2.neg⟩

namespace Lifts
variable (H : A.Lifts)

lemma puiseux : Puiseux H.weight := by
  rcases H.power with h|⟨k,hk,h⟩
  · rw [h]; exact puiseux_zero
  rw [h]; exact Puiseux.power (zero_lt_one.trans hk)

lemma nonneg (hp : 0 ≤ p) : 0 ≤ H.weight p := by
  rcases H.power with h|⟨k,_,h⟩
  · rw [h]
  rw [h]; exact Real.rpow_nonneg hp _

def flip : A.flip.Lifts where
  upper := fun p => -H.lower p
  lower := fun p => -H.upper p
  weight := H.weight
  c := H.c
  C := H.C
  δ := H.δ
  top := H.bottom.neg
  bottom := H.top.neg
  power := H.power
  pos := H.pos
  coeff := H.coeff
  rad := H.rad
  charges := by
    constructor
    · intro p hp q hq t ht
      rw [value_flip,add_comm]
      exact H.charges.gap _ hq _ hp _ ht
    · intro p hp q hq t ht
      rw [gainAt_flip]
      exact H.charges.prefix_right _ hq _ hp _ ht
    intro p hp q hq t ht
    rw [gainAt_flip]
    exact H.charges.prefix_left _ hq _ hp _ ht

end Lifts

lemma Barrier.lifts (h : A.Barrier f) (hi : InitialHeight f) : Nonempty A.Lifts := by
  obtain ⟨r,hr,he⟩ := h
  have hh (p : ℝ) (hp : p ∈ Icc 0 (r/2)) : p ∈ Ico 0 r :=
    ⟨hp.1,hp.2.trans_lt (half_lt_self hr)⟩
  refine ⟨f,f,fun _ => 0,1,1,r/2,hi,hi,.inl rfl,one_pos,one_pos,half_pos hr,?_⟩
  constructor <;> intro p hp q hq t ht <;>
    simpa [gainAt] using he _ (hh _ hp) _ (hh _ hq) _ (hh _ ht)

lemma Controlled.cost (h : A.Controlled f k η C) (hk : 1 < k) (hc : 0 < C)
    (hp : p ∈ Ico 0 η) (hq : q ∈ Ico 0 η) (ht : t ∈ Ico 0 η) (hs : C*t ≤ 1/2) :
    A.gainAt f t p q ≤ (C*2^(k:ℝ))*t*(min p q)^(k:ℝ) := by
  have h₀ : 0 ≤ min p q := le_min hp.1 hq.1
  rcases le_or_gt (A.gainAt f t p q) 0 with hz|hz
  · exact hz.trans (mul_nonneg (mul_nonneg (by positivity) ht.1) (Real.rpow_nonneg h₀ _))
  obtain ⟨_,_,he,hu⟩ := h _ hp _ hq _ ht hz
  have ha : max p q ≤ 2 * min p q := by
    have hh := he.trans (mul_le_mul_of_nonneg_right hs (hp.1.trans (le_max_left _ _)))
    rw [abs_le] at hh
    rcases le_total p q with hh'|hh'
    · rw [max_eq_right hh'] at hh ⊢
      rw [min_eq_left hh']
      linarith only [hh.1]
    rw [max_eq_left hh'] at hh ⊢
    rw [min_eq_right hh']
    linarith only [hh.2]
  have hk' : 0 ≤ (k:ℝ) := by exact_mod_cast (zero_lt_one.trans hk).le
  refine hu.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (hp.1.trans (le_max_left _ _)) ha hk') (mul_nonneg hc.le ht.1)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₀]
  ring

end Study
end System
end STLC3
