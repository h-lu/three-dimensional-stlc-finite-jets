/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TripCover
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

def Rising (Z : Axis) (μ : ℝ) (p : ℝ → State) (u v : ℝ) :=
  ∀ s ∈ Icc u v, ∀ t ∈ Icc s v, ConeJump Z μ (p s) (p t)

def SegmentType (X : System m) (L Z : Axis) (μ : ℝ) (p : ℝ → ℝ → State)
    (τ : ℝ → ℝ) (s : ℝ) :=
  (∀ᶠ r in 𝓝[>] (0:ℝ), SlowPiece (p r) s (s+1) (τ r) 0) ∨
  (∃ i, X.speed L i ≠ 0 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), FastPiece X i (p r) s (s+1) (τ r)) ∨
  (∀ᶠ r in 𝓝[>] (0:ℝ), Rising Z μ (p r) s (s+1))

/-- A finite list of genuine pieces with all the data retained
before heights are compared or increments deleted. -/
structure Itinerary (X : System m) (L Z : Axis) (μ : ℝ) (U V : Move) (B : Pack E)
    (N : ℕ) (p : ℝ → ℝ → State) (τ : ℝ → ℝ) : Prop where
  known : KnownCurve p
  small : Confined N p
  cont : ∀ᶠ r in 𝓝[>] (0:ℝ), ContinuousOn (p r) (Icc (0:ℝ) N)
  slices : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), Slices U V Z μ B t N (p r)
  types : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, j < N → SegmentType X L Z μ p (fun r => C*τ r) j

lemma Rising.slow (h : Rising Z μ p' (j':ℝ) (j'+1)) (hj : j' < N)
    (ht : 0 ≤ t)
    (he : ∀ s ∈ Icc (0:ℝ) N, ∀ w ∈ Icc (0:ℝ) N, ConeJump Z μ (p' s) (p' w) →
      ‖p' w-p' s‖ ≤ ε) :
    SlowPiece p' (j':ℝ) (j'+1) t ε := by
  intro s hs w hw
  apply le_add_of_nonneg_of_le (mul_nonneg ht (norm_nonneg _))
  rcases le_total s w with h'|h'
  · exact he _ (slot_in hj hs) _ (slot_in hj hw) (h _ hs _ ⟨h',hw.2⟩)
  rw [norm_sub_rev]
  exact he _ (slot_in hj hw) _ (slot_in hj hs) (h _ hw _ ⟨h',hs.2⟩)

lemma Itinerary.parts (h : Itinerary X L Z μ U V' B N p₀ τ)
    (hj : TinyJumps Z μ N e₀ p₀) (ht : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ τ r) :
    ∃ C : ℝ, 0 < C ∧ Parts X L N p₀ (fun r => C*τ r) (fun r => r^e₀) := by
  obtain ⟨C,hc,he⟩ := h.types
  refine ⟨C,hc,?_⟩
  intro j h
  rcases he j h with hs|hf|hr
  · left
    filter_upwards [hs,self_mem_nhdsWithin] with r hh hp s hs w hw
    exact (hh s hs w hw).trans (add_le_add le_rfl (pow_pos hp e₀).le)
  · exact .inr hf
  left
  filter_upwards [hr,hj,ht] with r hr hj ht
  exact hr.slow h (mul_nonneg hc.le ht) hj

structure TimeLaw (τ G : ℝ → ℝ) (D : ℕ) : Prop where
  known : one.known G
  nonneg : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ τ r
  small : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0)
  slow : Tendsto (fun r => τ r*r/G r) (𝓝[>] (0:ℝ)) (𝓝 0)
  lower : ∀ᶠ r in 𝓝[>] (0:ℝ), r^D ≤ G r

lemma TimeLaw.pace (h : TimeLaw τ G D) (hc : 0 < C) (hh : 1 < e₀) (hg : D < e₀) :
    Pace (fun r => C*τ r) (fun r => r^e₀) G := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ C*τ r ∧ 0 ≤ r^e₀ :=
    (h.nonneg.and eventually_mem_nhdsWithin).mono fun _ e =>
      ⟨mul_nonneg hc.le e.1,(pow_pos e.2 _).le⟩
  have ht := h.small.const_mul C
  rw [mul_zero] at ht
  refine ⟨he,ht,?_,?_,?_⟩
  · apply squeeze_zero' _ _ (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds)
    · exact (he.and eventually_mem_nhdsWithin).mono fun _ e => div_nonneg e.1.2 (le_of_lt e.2)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    rw [div_le_iff₀ hr.1,← sq]
    exact pow_le_pow_of_le_one hr.1.le hr.2.le hh
  · simpa only [mul_assoc,mul_div_assoc,mul_zero] using h.slow.const_mul C
  apply squeeze_zero' _ _ (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
    from tendsto_id'.mpr nhdsWithin_le_nhds)
  · filter_upwards [h.lower,self_mem_nhdsWithin] with r hh hr
    exact div_nonneg (pow_pos hr _).le ((pow_pos hr _).le.trans hh)
  filter_upwards [h.lower,Ioo_mem_nhdsGT one_pos] with r hl hr
  rw [div_le_iff₀ ((pow_pos hr.1 _).trans_le hl),mul_comm]
  apply (pow_le_pow_of_le_one hr.1.le hr.2.le hg).trans
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right hl hr.1.le

end Cut
end System
end STLC3
