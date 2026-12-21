/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Slices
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

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

def Between (f g : ℝ → ℝ) (p q x y : ℝ) :=
  (x = f p ∧ y = f q) ∨ (x = g p ∧ y = g q)

/-- One actual test, including its final increment. A forward and a
reverse comparison path are retained between any ordered two times. -/
structure Trip (A : Study) (U V : Move) (f g : ℝ → ℝ) (t b r ε : ℝ)
    (N : ℕ) (z : ℝ → State) (p q : ℝ) : Prop where
  first : p ∈ Ioc 0 b
  last : q ∈ Ioc 0 b
  outer : p = r ∨ q = r
  initial : A.frame.P (z 0) = p • A.dir
  terminal : A.frame.P (z N) = q • A.dir
  through : ∀ s ∈ Icc (0:ℝ) N, A.Through U V f g t b p q (z s) ε
  sub : ∀ s ∈ Icc (0:ℝ) N, ∀ w ∈ Icc (0:ℝ) N, Subpath U V t (z s) (z w) ε

lemma Slices.trip (h : Slices U V' A'.frame.Z μ B t N p')
    (hc : A'.Corridor (U.many N) (V'.many N) f g c d₁ t b δ)
    (hp : u ∈ Ioc 0 b) (hq : v ∈ Ioc 0 b) (hr : u = r ∨ v = r)
    (hf : Between f g u v x y)
    (hi : p' 0 = A'.atRay u x) (hl : p' N = A'.atRay v y)
    (h₁ : |f u - g u| ≤ η) (h₂ : |f v-g v| ≤ η)
    (he : 2*A'.frame.invNorm*η ≤ ε) :
    Trip A' (U.many N) (V'.many N) f g t b r ε N p' u v := by
  have ht : t ∈ Icc 0 t := ⟨hc.time.le,le_rfl⟩
  have hn : 0 ≤ ε := (mul_nonneg (mul_nonneg zero_le_two A'.frame.invNorm_nonneg)
    ((abs_nonneg _).trans h₁)).trans he
  refine ⟨hp,hq,hr,by rw [hi,Study.plane],by rw [hl,Study.plane],?_,?_⟩
  · intro s hs
    obtain ⟨hu,hv⟩ := h.travel (show Boundaries N 0 s from ⟨le_rfl,hs⟩)
    obtain ⟨hw,hz⟩ := h.travel (show Boundaries N s N from ⟨hs.1,hs.2,le_rfl⟩)
    rw [hi] at hu hv
    rw [hl] at hw hz
    exact (hc.through hp hq hf h₁ h₂ (Move.mem_upto ht hu) (Move.mem_upto ht hz)
      ⟨_,Move.mem_upto ht hw,show ‖A'.atRay v y-A'.atRay v y‖ ≤ 0 by simp⟩
      ⟨_,Move.mem_upto ht hv,by simp⟩).enlarge (by rwa [zero_add])
  intro s hs w hw
  refine ⟨p' w,?_,by rw [sub_self,norm_zero]; exact hn⟩
  rcases le_total s w with hsw|hsw
  · exact .inl (Move.mem_upto ht (h.travel ⟨hs.1,hsw,hw.2⟩).1)
  exact .inr (Move.mem_upto ht (h.travel ⟨hw.1,hsw,hs.2⟩).2)

namespace Trip
variable (h : Trip A' U V' f g t b r ε N p' u v)
include h

lemma touch (hs : s ∈ Icc (0:ℝ) N) : A'.Touch U V' f g t b (p' s) ε :=
  (h.through _ hs).touch

lemma outside : ∃ s ∈ Icc (0:ℝ) N, A'.frame.P (p' s) = r • A'.dir := by
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  rcases h.outer with h'|h'
  · exact ⟨_,left_mem_Icc.mpr hn,by rw [h.initial,h']⟩
  exact ⟨_,right_mem_Icc.mpr hn,by rw [h.terminal,h']⟩

lemma jump_bound (hc : A'.Corridor U V' f g c d₁ t b δ)
    (hμ : 0 ≤ μ) (hα : c*‖A'.frame.P‖*μ ≤ 1/2)
    (hs : s ∈ Icc (0:ℝ) N) (hw : w₁ ∈ Icc (0:ℝ) N)
    (hj : ConeJump A'.frame.Z μ (p' s) (p' w₁)) :
    ‖p' w₁-p' s‖ ≤ 2*μ*A'.frame.penaltyNorm c*(ε+ε) :=
  hc.increment (h.touch hs).1 (h.touch hw).2 hμ hα hj.1 hj.2

lemma away (hc : A'.Corridor U V' f g c d₁ t b δ)
    (hr : r ∈ Ioc 0 b) (hα : Corridor.avoidCost A'.frame c*r < 1)
    (he : ε ≤ r^(d₁+1)) (hs : s ∈ Icc (0:ℝ) N) (hs' : ‖p' s‖ ≤ δ) :
    r^(d₁+1) < ‖A'.frame.P (p' s)‖ := by
  obtain ⟨w,hw,hh⟩ := h.outside
  have hn := (h.touch hs).1.nonneg
  exact hc.away_zero hr hα (h.touch hs) (h.touch hw) hs' (h.sub _ hs _ hw)
    (by rw [hh,sub_self,norm_zero]; exact hn) he

end Trip

end Cut
end System
end STLC3
