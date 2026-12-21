/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestBounds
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

def Pads (B : Pack E) :=
  ∀ᶠ z : ℝ × State in 𝓝 0, 0 ≤ z.1 → B.Pass z.1 z.2 z.2 0

lemma pass_zero : B.Pass t p q 0 ↔ ∃ u ∈ B.box, B.eval ((t,u),p) = q := by
  unfold Pack.Pass
  simp only [norm_le_zero_iff,sub_eq_zero]

lemma join_zero (hp : B.Pass t p q 0) (hq : B'.Pass t q w 0) : (B.seq B').Pass t p w 0 := by
  obtain ⟨u,hu,he⟩ := pass_zero.mp hp
  obtain ⟨v,hv,he'⟩ := pass_zero.mp hq
  exact pass_zero.mpr ⟨(u,v),⟨hu,hv⟩,by
    change B'.eval ((t,v),B.eval ((t,u),p)) = w
    rw [he,he']⟩

lemma Pads.seq (h : Pads B) (h' : Pads B') : Pads (B.seq B') := by
  filter_upwards [h,h'] with z hh hh' ht
  exact join_zero (hh ht) (hh' ht)

lemma Pads.uniform (h : Pads B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ x : State, ‖x‖ ≤ δ → B.Pass t x x 0 := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  refine ⟨δ/2,half_pos hδ,fun x hx => hb (a := (t,x)) ?_ ht.1.le⟩
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht.1.le]
  exact max_lt ht.2 (hx.trans_lt (half_lt_self hδ))

/-- A comparison family for both directions and its compact
analytic replay parameters in the original time direction. -/
structure Kit (X : System m) (Z : Axis) where
  Parameters : Type
  [group : NormedAddCommGroup Parameters]
  [space : NormedSpace ℝ Parameters]
  [finite : FiniteDimensional ℝ Parameters]
  plus : Move
  minus : Move
  pack : Pack Parameters
  forward : plus.Valid X Z
  backward : minus.Valid X.opposite (-Z)
  uses : pack.Uses plus
  pads : Pads pack

attribute [instance] Kit.group Kit.space Kit.finite

namespace Kit
variable (K J : Kit X Z)

def join : Kit X Z where
  Parameters := K.Parameters × J.Parameters
  plus := K.plus.seq J.plus
  minus := J.minus.seq K.minus
  pack := K.pack.seq J.pack
  forward := K.forward.seq J.forward
  backward := J.backward.seq K.backward
  uses := K.uses.seq J.uses
  pads := K.pads.seq J.pads

def Supports (L : Axis) (μ : ℝ) (N : ℕ) (rev : Bool) (M : Move) :=
  PlaysMove X L Z μ K.plus K.minus K.pack N rev M

def Expands (μ : ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ x y : State, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
    SliceMove K.plus K.minus Z μ K.pack t x y →
    SliceMove J.plus J.minus Z μ J.pack t x y

lemma left (μ : ℝ) : K.Expands (K.join J) μ := by
  filter_upwards [J.pads.uniform,self_mem_nhdsWithin] with t ht hh
  obtain ⟨δ,hδ,he⟩ := ht
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy hv
  have ht := (show 0 < t from hh).le
  refine ⟨⟨y,hv.forward,J.forward.hold _ _ ht⟩,
    ⟨y,J.backward.hold _ _ ht,hv.backward⟩,?_⟩
  rcases hv.replay with hp|⟨hj,hp⟩
  · exact .inl (join_zero hp (he _ hy))
  exact .inr ⟨hj,join_zero hp (he _ hx)⟩

lemma right (μ : ℝ) : J.Expands (K.join J) μ := by
  filter_upwards [K.pads.uniform,self_mem_nhdsWithin] with t ht hh
  obtain ⟨δ,hδ,he⟩ := ht
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy hv
  have ht := (show 0 < t from hh).le
  refine ⟨⟨x,K.forward.hold _ _ ht,hv.forward⟩,
    ⟨x,hv.backward,K.backward.hold _ _ ht⟩,?_⟩
  rcases hv.replay with hp|⟨hj,hp⟩
  · exact .inl (join_zero (he _ hx) hp)
  exact .inr ⟨hj,join_zero (he _ hx) hp⟩

end Kit

end Cut
end System
end STLC3
