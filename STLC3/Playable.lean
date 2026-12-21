/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Kit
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

variable {M₁ M₂ : Move} {O : Outlet}

variable {H₀ : ContactSequence A'} {i₀ : ℕ} {A₀ : Study} {β₀ : ℚ}

variable {K J : Kit X Z}

namespace Kit.Expands
variable (h : K.Expands J μ)
include h

lemma itinerary (hp : Itinerary X L Z μ K.plus K.minus K.pack N p₀ τ) :
    Itinerary X L Z μ J.plus J.minus J.pack N p₀ τ := by
  refine ⟨hp.known,hp.small,hp.cont,?_,hp.types⟩
  filter_upwards [h,hp.slices] with t ht he
  obtain ⟨δ,hδ,hs⟩ := ht
  filter_upwards [he,hp.small _ hδ] with r he hb j hj u hu v hv
  exact hs _ _ (hb u (slot_in hj hu)) (hb v (slot_in hj ⟨hu.1.trans hv.1,hv.2⟩))
    (he _ hj _ hu _ hv)

lemma connect (hp : Connect X L Z μ K.plus K.minus K.pack N τ p' q') :
    Connect X L Z μ J.plus J.minus J.pack N τ p' q' := by
  obtain ⟨p,hp,hh⟩ := hp
  exact ⟨_,h.itinerary hp,hh⟩

lemma supports (hp : K.Supports L μ N rev M₁) : J.Supports L μ N rev M₁ := by
  intro τ x y ht hx hy hs hn hz he
  have hh := hp ht hx hy hs hn hz he
  cases rev <;> exact h.connect hh

lemma jumps (hp : CanJump K.plus K.minus Z μ K.pack) : CanJump J.plus J.minus Z μ J.pack := by
  filter_upwards [h,hp] with t ht hp
  obtain ⟨d,hd,he⟩ := ht
  obtain ⟨r,hr,hp⟩ := hp
  refine ⟨_,lt_min hd hr,?_⟩
  intro x y hx hy hh
  rw [le_min_iff] at hx hy
  exact he _ _ hx.1 hy.1 (hp _ _ hx.2 hy.2 hh)

end Kit.Expands

def Playable (X : System m) (L Z : Axis) (μ : ℝ) (N : ℕ) (rev : Bool) (M : Move) :=
  ∃ K : Kit X Z, K.Supports L μ N rev M

namespace Playable

lemma choose (h : Playable X L Z μ N rev M₁) (h' : Playable X L Z μ N rev M₂)
    (ht : Rel M₁) : Playable X L Z μ N rev (M₁.choose M₂) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨J,hJ⟩ := h'
  exact ⟨K.join J,PlaysMove.choose ((K.left J μ).supports hK) ((K.right J μ).supports hJ) ht⟩

lemma seq (h : Playable X L Z μ N rev M₁) (h' : Playable X L Z μ M rev M₂)
    (ht : Rel M₁) (hu : Rel M₂) : Playable X L Z μ (N+M) rev (M₁.seq M₂) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨J,hJ⟩ := h'
  exact ⟨K.join J,PlaysMove.seq ((K.left J μ).supports hK) ((K.right J μ).supports hJ) ht hu⟩

lemma many {Y : System m} {L' : Axis}
    (h : Playable X L Z μ 1 rev M₁) (hv : M₁.Valid Y L') (N : ℕ) :
    Playable X L Z μ N rev (M₁.many N) := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,PlaysMove.many hK hv N⟩

lemma follow (h : Playable X L Z μ N rev M₁) {S : ℝ × State → Prop} :
    Playable X L Z μ N rev ((Outlet.first S).follow M₁).motion := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,PlaysMove.follow hK⟩

lemma weaken (h : Playable X L Z μ N rev M₁)
    (he : ∀ᶠ z in 𝓝 (0:ℝ × State), 0 ≤ z.1 → ∀ y, M₂ (z.1,z.2,y) → M₁ (z.1,z.2,y)) :
    Playable X L Z μ N rev M₂ := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  intro τ x y ht hx hy hs hn hz hv
  apply hK ht hx hy hs hn hz
  filter_upwards [hv,hn,(hs.prodMk_nhds hz).eventually he] with r h₁ h₂ h₃
  exact h₃ h₂ _ h₁

end Playable

end Cut
end System
end STLC3
