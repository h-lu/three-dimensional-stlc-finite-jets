/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MovePlay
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

lemma PlaysMove.follow (h : PlaysMove X L Z μ U V' B N rev M₁)
    {S : ℝ × State → Prop} :
    PlaysMove X L Z μ U V' B N rev ((Outlet.first S).follow M₁).motion := by
  intro τ x y ht hx hy hs hn hz he
  apply h ht hx hy hs hn hz
  filter_upwards [he] with r hr
  obtain ⟨p,hp,z,hz,hm⟩ := hr
  change x r = z ∨ _ at hz
  rcases hz with h|h
  · rwa [h]
  exact (hp.ne' h.1).elim

/-- Only the positive-radius motion of an outlet enters a selected
strict test. At zero the source is still part of the value function. -/
structure PlayStudy (A : Study) (X : System m) (a : ℝ) (U V : Move) (B : Pack E)
    (μ : ℝ) (N M : ℕ) : Prop where
  pos : 0 ≤ μ
  price : A.frame.invNorm*(A.price⁻¹+1) ≤ μ
  forward : U.Valid X A.frame.Z
  backward : V.Valid X.opposite (-A.frame.Z)
  replay : B.Uses U
  jump : CanJump U V A.frame.Z μ B
  left : PlaysMove X (T A.frame a) A.frame.Z μ U V B N false A.left.motion
  right : PlaysMove X (T A.frame a) A.frame.Z μ U V B M true A.right.motion

lemma unflip_strike {w : SplitPoint}
    (h : A'.flip.Strike t v u (-y) (-x) w) :
    A'.Strike t u v x y (w.1,w.2.2,w.2.1) := by
  obtain ⟨ht,hl,hr,hg⟩ := h
  rw [Study.at_flip] at hl hr
  refine ⟨ht,hr,hl,?_⟩
  change 0 < A'.frame.gain A'.price w.2.2 w.2.1
  simp only [Study.flip,Frame.gain,Frame.flip_Z,Frame.flip_P] at hg
  unfold Frame.gain
  rw [norm_sub_rev]
  linarith only [hg]

lemma ray_tuple (A : Study) (hf : Puiseux f) (hu : Zoom u₀) :
    one.Tuple (fun r => A.atRay (u₀ r) (f (u₀ r))) :=
  A.ray_func one ((one.tuple_scalar hu.known).prod (one.tuple_scalar (hu.pull hf.known)))

namespace PlayStudy
variable (h : PlayStudy A' X a U V' B μ N M)
include h

theorem realize (ha : A'.Valid X) (hf : Puiseux f) (hu : Zoom u₀) (hv : Zoom v₀)
    (ht : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0))
    {w : ℝ → SplitPoint} (hw : one.Tuple w)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ),
      A'.Strike (τ r) (u₀ r) (v₀ r) (f (u₀ r)) (f (v₀ r)) (w r)) :
    Connect X (T A'.frame a) A'.frame.Z μ U V' B (N+1+M) τ
      (fun r => A'.atRay (u₀ r) (f (u₀ r))) (fun r => A'.atRay (v₀ r) (f (v₀ r))) := by
  have hs := he.mono fun _ hh => hh.1.1
  have hb := he.mono fun _ hh => hh.1.2
  have ht' := squeeze_zero' hs hb ht
  have hl : Connect X (T A'.frame a) A'.frame.Z μ U V' B N (fun r => (w r).1)
      (fun r => A'.atRay (u₀ r) (f (u₀ r))) (fun r => (w r).2.1) :=
    h.left hw.left.scalar (ray_tuple _ hf hu) hw.right.left ht' hs
      ((ray_limit A' hf).comp hu.tends) ((he.and hu.pos).mono fun _ hh =>
        ⟨_,hh.2,hh.1.2.1⟩)
  have hr : Connect X (T A'.frame a) A'.frame.Z μ U V' B M (fun r => (w r).1)
      (fun r => (w r).2.2) (fun r => A'.atRay (v₀ r) (f (v₀ r))) :=
    h.right hw.left.scalar (ray_tuple _ hf hv) hw.right.right ht' hs
      ((ray_limit A' hf).comp hv.tends) ((he.and hv.pos).mono fun _ hh =>
        ⟨_,hh.2,hh.1.2.2.1⟩)
  have hj : ∀ᶠ r in 𝓝[>] (0:ℝ), ConeJump A'.frame.Z μ (w r).2.1 (w r).2.2 := by
    filter_upwards [he] with r he
    obtain ⟨hp,hg⟩ := Frame.gain_jump ha.pos he.2.2.2
    exact ⟨hp.le,hg.trans (mul_le_mul_of_nonneg_right h.price hp.le)⟩
  have hh := h.jump.connect hw.right.left hw.right.right hl.small.2 hr.small.1 hj
    X (T A'.frame a) (fun r => (w r).1)
  exact (((hl.append hh hs).append hr hs).enlarge hb)

end PlayStudy

end Cut
end System
end STLC3
