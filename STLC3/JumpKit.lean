/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Playable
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

def jumpKit (X : System m) (Z : Axis) (μ : ℝ) : Kit X Z where
  Parameters := ℝ
  plus := Move.jumps Z μ
  minus := Move.jumps (-Z) μ
  pack := Pack.empty
  forward := Move.jumps_valid ..
  backward := Move.jumps_valid ..
  uses := Eventually.of_forall fun _ ht _ _ => (Move.jumps_valid X Z μ).hold _ _ ht
  pads := Eventually.of_forall fun _ _ => pass_zero.mpr ⟨0,rfl,rfl⟩

lemma ConeJump.neg (h : ConeJump Z μ p q) : ConeJump (-Z) μ q p := by
  have he : (-Z) (p-q) = Z (q-p) := by simp
  unfold ConeJump
  rw [he,norm_sub_rev]
  exact h

lemma ConeJump.widen (h : ConeJump Z c p q) (hc : c ≤ μ) : ConeJump Z μ p q :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hc h.1)⟩

lemma jumpKit_ready (X : System m) (Z : Axis) (μ : ℝ) :
    CanJump (jumpKit X Z μ).plus (jumpKit X Z μ).minus Z μ (jumpKit X Z μ).pack := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨t/2,half_pos ht,?_⟩
  intro x y hx hy hj
  have hn : ‖y-x‖ ≤ t := (norm_sub_le _ _).trans (by linarith only [hx,hy])
  exact ⟨⟨hj.1,hj.2,hn⟩,⟨hj.neg.1,hj.neg.2,by rwa [norm_sub_rev]⟩,
    .inr ⟨hj,pass_zero.mpr ⟨0,rfl,rfl⟩⟩⟩

lemma jumps_small (ht : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hx : Tendsto p' (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), Move.jumps Z μ (τ r,p' r,q' r)) :
    Tendsto q' (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun r => q' r - p' r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (he.mono fun _ h => h.2.2) ht)
  simpa only [sub_add_cancel,zero_add] using hh.add hx

lemma jump_forward (X : System m) (L Z : Axis) (hc : c ≤ μ) :
    Playable X L Z μ 1 false (Move.jumps Z c) := by
  refine ⟨jumpKit X Z μ,?_⟩
  intro τ x y _ hx hy ht _ hs he
  exact (jumpKit_ready X Z μ).connect hx hy hs (jumps_small ht hs he)
    (he.mono fun _ h => (show ConeJump Z c _ _ from ⟨h.1,h.2.1⟩).widen hc) X L τ

lemma jump_backward (X : System m) (L Z : Axis) (hc : c ≤ μ) :
    Playable X L Z μ 1 true (Move.jumps (-Z) c) := by
  refine ⟨jumpKit X Z μ,?_⟩
  intro τ x y _ hx hy ht _ hs he
  apply (jumpKit_ready X Z μ).connect hy hx (jumps_small ht hs he) hs _ X L τ
  filter_upwards [he] with r he
  have hh : ConeJump (-Z) c (x r) (y r) := ⟨he.1,he.2.1⟩
  simpa only [neg_neg] using (hh.widen hc).neg

theorem playable_ray (ha : A'.Valid X)
    (hd : A'.dir = direction a) (ho : A'.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬X.PowerBall) (hg : Generic A'.frame X a)
    (hn : Distinct X (T A'.frame a)) (hb : A'.Bracket β₀)
    (hp : 0 ≤ μ) (hμ : A'.frame.invNorm*(A'.price⁻¹+1) ≤ μ)
    (hl : Playable X (T A'.frame a) A'.frame.Z μ N false A'.left.motion)
    (hr : Playable X (T A'.frame a) A'.frame.Z μ M true A'.right.motion) : A'.RayBound := by
  obtain ⟨K,hK⟩ := hl
  obtain ⟨J,hJ⟩ := hr
  let R := K.join J
  let P := jumpKit X A'.frame.Z μ
  let Q := R.join P
  have h : PlayStudy A' X a Q.plus Q.minus Q.pack μ N M :=
    ⟨hp,hμ,Q.forward,Q.backward,Q.uses,(R.right P μ).jumps (jumpKit_ready ..),
      (R.left P μ).supports ((K.left J μ).supports hK),
      (R.left P μ).supports ((K.right J μ).supports hJ)⟩
  exact h.ray ha hd ho hX hfail hg hn hb

end Cut
end System
end STLC3
