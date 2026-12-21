/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwoGap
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

variable {A : Study} {r p q z w u v t R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j β : ℚ} {ε η : ℝ}


variable {M N : Move} {i n k d : ℕ} {s δ μ α β' : ℝ}
variable {H : ContactSequence A}

variable {x' y' : State}

open Cut

/-- A position on a path oriented from radius p to radius q. The
two forward continuations (one in reverse time) are retained together
with the incoming comparisons. -/
structure Through (A : Study) (M N : Move) (f g : ℝ → ℝ)
    (t b p q : ℝ) (x : State) (ε : ℝ) : Prop where
  touch : A.Touch M N f g t b x ε
  forward : FlowTo M t x (A.atRay q (f q)) ε
  backward : FlowTo N t x (A.atRay p (g p)) ε

lemma Through.enlarge (h : A.Through M N f g t b p q x ε) (he : ε ≤ η) :
    A.Through M N f g t b p q x η :=
  ⟨h.touch.enlarge he,h.forward.enlarge he,h.backward.enlarge he⟩

namespace Corridor
variable (h : A.Corridor M N f g a d t b δ)
include h

lemma through_shift (he : A.Through M N f g t b p q x ε) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) :
    A.Through M N f g t b p q y (ε + 2*‖y-x‖) := by
  have hb : ε + ‖x-y‖ ≤ ε + 2*‖y-x‖ := by
    rw [norm_sub_rev]; linarith only [norm_nonneg (y-x)]
  exact ⟨⟨(he.touch.1.shift le_rfl).enlarge hb,(he.touch.2.shift le_rfl).enlarge hb⟩,
    (he.forward.shift h.shiftM hx hy).enlarge (add_comm _ _).le,
    (he.backward.shift h.shiftN hx hy).enlarge (add_comm _ _).le⟩

lemma through (hp : p ∈ Ioc 0 b) (hq : q ∈ Ioc 0 b)
    (hu : w = f p ∧ z = f q ∨ w = g p ∧ z = g q)
    (h₁ : |f p-g p| ≤ ε) (h₂ : |f q-g q| ≤ ε)
    (hl : M.upto (t,A.atRay p w,x)) (hr : N.upto (t,A.atRay q z,x))
    (hf : FlowTo M t x (A.atRay q z) η) (hg : FlowTo N t x (A.atRay p w) η) :
    A.Through M N f g t b p q x (η + 2*A.frame.invNorm*ε) := by
  have hη : 0 ≤ η := by obtain ⟨v,_,hv⟩ := hf; exact (norm_nonneg _).trans hv
  have hε := (abs_nonneg _).trans h₁
  have hi := A.frame.invNorm_nonneg
  have hv : 0 ≤ 2*A.frame.invNorm*ε := by positivity
  have hv' : A.frame.invNorm*ε ≤ 2*A.frame.invNorm*ε := by linarith only [hv]
  have hm := mul_nonneg (zero_le_two (α := ℝ)) hi
  have hp' : p ∈ Icc 0 b := ⟨hp.1.le,hp.2⟩
  have hq' : q ∈ Icc 0 b := ⟨hq.1.le,hq.2⟩
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨⟨⟨p,hp',x,hl,by rw [sub_self,norm_zero]; exact add_nonneg hη hv⟩,
      (h.change_target hq' hr).enlarge ((mul_le_mul_of_nonneg_left h₂ hm).trans
        (le_add_of_nonneg_left hη))⟩,hf.enlarge (le_add_of_nonneg_right hv),hg.adjust ?_⟩
    exact (A.at_sub ..).trans ((mul_le_mul_of_nonneg_left h₁ hi).trans hv')
  refine ⟨⟨(h.change_start hp' hl).enlarge ((mul_le_mul_of_nonneg_left h₁ hm).trans
    (le_add_of_nonneg_left hη)),⟨q,hq',x,hr,by rw [sub_self,norm_zero]; exact add_nonneg hη hv⟩⟩,
    hf.adjust ?_,hg.enlarge (le_add_of_nonneg_right hv)⟩
  rw [norm_sub_rev]
  exact (A.at_sub ..).trans ((mul_le_mul_of_nonneg_left h₂ hi).trans hv')

lemma remote (ht : A.TwoGap X M N f g a k t b)
    (hp : p ∈ Ioc 0 b) (hq : q ∈ Ioc 0 b)
    (h₁ : μ ≤ p^k) (h₂ : μ ≤ q^k)
    (hx : A.Through M N f g t b p q x ε)
    (hu : ‖x‖ + η ≤ δ) (hε : A.frame.penaltyNorm a*(2*η+ε) < μ) :
    ∀ z ∈ twoPaths X t, η ≤ ‖z-x‖ := by
  intro z hz
  by_contra! he
  have hb : ‖x‖ ≤ δ := by linarith only [norm_nonneg (z-x),he,hu]
  have hb' : ‖z‖ ≤ δ := by linarith only [norm_le_norm_sub_add z x,he,hu]
  have hle := mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left he.le (zero_le_two (α := ℝ))) ε) (A.frame.penaltyNorm_nonneg h.pos.le)
  rcases hz with hz|hz
  · have hh := ht.left_error h.pos hq hz (hx.forward.shift h.shiftM hb hb')
    exact (h₂.trans (hh.trans hle)).not_gt hε
  have hh := ht.right_error h.pos hp hz (hx.backward.shift h.shiftN hb hb')
  exact (h₁.trans (hh.trans hle)).not_gt hε

theorem remote_power (ht : A.TwoGap X M N f g a k t b) (n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc 0 b, ∀ q ∈ Ioc 0 b, r^n ≤ p → r^n ≤ q →
    ∀ x, ‖x‖ ≤ δ/2 → A.Through M N f g t b p q x (r^(n*k+1)) →
      Transit.Remote X t (n*k+1) r x := by
  have hh := (powers (Nat.succ_pos (n*k))).mono_right nhdsWithin_le_nhds
  have hp : Tendsto (fun r : ℝ => 3*A.frame.penaltyNorm a*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul (3*A.frame.penaltyNorm a)
  filter_upwards [hp.eventually_lt_const one_pos,hh.eventually_le_const (half_pos h.size),
    self_mem_nhdsWithin] with r hp hu hr p h₁ q h₂ h₃ h₄ x hb hx
  change r^(n*k+1) ≤ δ/2 at hu
  have hv := (pow_pos (show 0 < r from hr) n).le
  refine h.remote ht h₁ h₂ (pow_le_pow_left₀ hv h₃ k) (pow_le_pow_left₀ hv h₄ k) hx
    (by linarith only [hu,hb]) ?_
  rw [← pow_mul,pow_succ]
  linarith only [mul_lt_mul_of_pos_right hp (pow_pos hr (n*k))]

end Corridor

end Study
end System
end STLC3
