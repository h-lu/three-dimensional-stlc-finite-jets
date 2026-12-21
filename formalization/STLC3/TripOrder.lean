/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TripScale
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

variable {e₀ : ℕ}

/-- Precision for one application of the finite path comparison.
D controls the initial radius change, d the gap from sources,
k the gap from two-letter endpoints, and n the replay precision. -/
def tripOrder (D d k n : ℕ) :=
  (d+2)*(n+2) + (d+2)*(d+1) + ((d+2)*k+1) + D + d + 3

def remoteOrder (d k : ℕ) := (d+2)*((d+2)*k+1)

structure Precise (D d k n h : ℕ) : Prop where
  visit : (d+2)*(n+2)+1 ≤ h
  both : (d+2)*(d+1) ≤ h
  outer : d+1 ≤ h
  far : (d+2)*k+1 ≤ h
  step : D < h
  high : 1 < h

lemma precise (D d k n : ℕ) : Precise D d k n (tripOrder D d k n) := by
  constructor <;> unfold tripOrder <;> omega

def Trips (A : Study) (U V : Move) (f g : ℝ → ℝ) (t b : ℝ)
    (N e : ℕ) (p : ℝ → ℝ → State) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ u v, Trip A U V f g t b r (r^(e+1)) N (p r) u v

def TinyJumps (Z : Axis) (μ : ℝ) (N e : ℕ) (p : ℝ → ℝ → State) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, ∀ w ∈ Icc (0:ℝ) N,
    ConeJump Z μ (p r s) (p r w) → ‖p r w-p r s‖ ≤ r^e

namespace Trips
variable (h : Trips A' U V' f g t b N e₀ p₀)
    (hc : A'.Corridor U V' f g c d₁ t b δ)
include h hc

lemma tiny (hμ : 0 ≤ μ) (hα : c*‖A'.frame.P‖*μ ≤ 1/2) :
    TinyJumps A'.frame.Z μ N e₀ p₀ := by
  filter_upwards [h,next_power (2*μ*A'.frame.penaltyNorm c*2) e₀]
    with r hr he s hs w hw hj
  obtain ⟨_,_,hr⟩ := hr
  exact (hr.jump_bound hc hμ hα hs hw hj).trans (le_trans (le_of_eq (by ring)) he)

lemma not_zero (he : d₁+1 ≤ e₀) (hs : Confined N p₀) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, A'.frame.P (p₀ r s) ≠ 0 := by
  filter_upwards [h,hs _ hc.size,limited A' c hc.rad,Ioo_mem_nhdsGT one_pos]
    with r hr hs hl hu s hb
  obtain ⟨_,_,hr⟩ := hr
  have hh := hr.away hc hl.mem hl.cost (pow_le_pow_of_le_one hu.1.le hu.2.le
    (he.trans (Nat.le_succ _))) hb (hs _ hb)
  exact norm_pos_iff.mp ((pow_pos hu.1 _).trans hh)

lemma size (ha : A'.dir = direction a) (he : 1 < e₀) :
    ∃ C, ∀ᶠ r in 𝓝[>] (0:ℝ), VisitBound A'.frame a C r N (p₀ r) := by
  let P := A'.frame.penaltyNorm c
  let K := A'.frame.invNorm
  have hp : 0 ≤ P := A'.frame.penaltyNorm_nonneg hc.pos.le
  have hk : 0 ≤ K := A'.frame.invNorm_nonneg
  have hh := hc.pos
  refine ⟨K*((1+c)*‖A'.dir‖+P),?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT one_pos] with r hr hu s hs hv hy
  obtain ⟨_,_,hr⟩ := hr
  have hm : ‖A'.frame.P (p₀ r s)‖ ≤ ‖A'.dir‖*r := by
    rw [horizontal_iff.mp hv.1,← ha,norm_smul,Real.norm_of_nonneg hv.2.le,mul_comm]
    exact mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
  have h₁ : r^(e₀+1) ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu.1.le hu.2.le
      (show 1 ≤ e₀+1 by omega)
  apply (hc.state_bound (hr.touch hs)).trans
  rw [mul_assoc K,add_mul _ P,mul_assoc (1+c)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left h₁ hp)) hk

end Trips

end Cut
end System
end STLC3
