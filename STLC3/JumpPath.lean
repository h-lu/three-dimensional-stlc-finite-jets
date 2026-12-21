/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JoinSegments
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

def jumpLine (p q : ℝ → State) (r s : ℝ) := p r + s • (q r-p r)

lemma jumpLine_known (hp : one.Tuple p') (hq : one.Tuple q') : KnownCurve (jumpLine p' q') := by
  intro β g K e he hK z hz J
  have hh := K.add (hK (hp J)) (K.mul hz (K.sub (hK (hq J)) (hK (hp J))))
  exact K.congr hh (Eventually.of_forall fun _ => by simp [jumpLine])

lemma jumpLine_small (hp : Tendsto p' (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q' (𝓝[>] 0) (𝓝 0)) :
    Confined 1 (jumpLine p' q') := by
  have ht := hp.norm.add (hq.sub hp).norm
  rw [sub_zero,norm_zero,zero_add] at ht
  intro δ hδ
  filter_upwards [ht.eventually_le_const hδ] with r hh s hs
  simp only [Nat.cast_one] at hs
  exact (norm_add_le _ _).trans ((add_le_add le_rfl (show ‖s • (q' r-p' r)‖ ≤ ‖q' r-p' r‖ by
    rw [norm_smul,Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2)).trans hh)

lemma ConeJump.segment (h : ConeJump Z μ (p' r) (q' r)) (hu : u ≤ v) :
    ConeJump Z μ (jumpLine p' q' r u) (jumpLine p' q' r v) := by
  have hv := sub_nonneg.mpr hu
  unfold ConeJump jumpLine
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_of_nonneg hv,map_smul,smul_eq_mul,
    mul_left_comm μ]
  exact ⟨mul_nonneg hv h.1,mul_le_mul_of_nonneg_left h.2 hv⟩

/-- Admissible increments in the comparison family. The size
threshold may depend on the common budget, not on a test radius. -/
def CanJump (U V : Move) (Z : Axis) (μ : ℝ) (B : Pack E) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ x y : State, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
    ConeJump Z μ x y → SliceMove U V Z μ B t x y

lemma CanJump.connect (h : CanJump U V' Z μ B)
    (h₁ : one.Tuple p') (h₂ : one.Tuple q')
    (hp : Tendsto p' (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q' (𝓝[>] 0) (𝓝 0))
    (hj : ∀ᶠ r in 𝓝[>] (0:ℝ), ConeJump Z μ (p' r) (q' r)) (X : System m)
    (L : Axis) (τ : ℝ → ℝ) : Connect X L Z μ U V' B 1 τ p' q' := by
  have hs := jumpLine_small hp hq
  refine ⟨_,⟨jumpLine_known h₁ h₂,hs,?_,?_,?_⟩,?_⟩
  · exact Eventually.of_forall fun _ =>
      (show Continuous (jumpLine p' q' _) by unfold jumpLine; fun_prop).continuousOn
  · filter_upwards [h] with t ht
    obtain ⟨δ,hδ,he⟩ := ht
    filter_upwards [hs _ hδ,hj] with r hs hj j hj' u hu v hv
    exact he _ _ (hs u (slot_in hj' hu)) (hs v (slot_in hj' ⟨hu.1.trans hv.1,hv.2⟩))
      (hj.segment hv.1)
  · exact ⟨1,one_pos,fun _ _ => .inr (.inr (hj.mono fun _ hh _ _ _ hv => hh.segment hv.1))⟩
  exact Eventually.of_forall fun _ => by simp [jumpLine]

lemma connect_idle (h₁ : one.Tuple p')
    (hp : Tendsto p' (𝓝[>] 0) (𝓝 0)) (X : System m)
    (L : Axis) (τ : ℝ → ℝ) : Connect X L Z μ U V' B 0 τ p' p' := by
  refine ⟨fun r _ => p' r,⟨?_,?_,?_,?_,?_⟩,Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩
  · exact fun _ _ _ _ _ hK _ _ J => hK (h₁ J)
  · intro δ hδ
    exact (hp.norm.eventually_le_const (by simpa using hδ : ‖(0:State)‖ < δ)).mono
      fun _ h _ _ => h
  · exact Eventually.of_forall fun _ => continuousOn_const
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ hj => (Nat.not_lt_zero _ hj).elim
  exact ⟨1,one_pos,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

end Cut
end System
end STLC3
