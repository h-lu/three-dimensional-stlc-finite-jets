/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NeutralControl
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

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

/-- The height condition at the origin is one-sided. -/
def InitialHeight (f : ℝ → ℝ) :=
  Puiseux f ∧ Tendsto (fun r => f r/r) (𝓝[>] 0) (𝓝 0)

/-- The two alternatives of the ray proposition, for gains
maximized over the chosen test family at budget t. -/
def RayBound (A : Study) :=
  (∃ f, InitialHeight f ∧ A.Barrier f) ∨
    ∃ f, InitialHeight f ∧ ∃ k : ℚ, 1 < k ∧ ∃ d η C : ℝ,
      0 < d ∧ 0 < η ∧ 0 < C ∧ ∀ θ ∈ Icc 0 d, A.Controlled (shift f k θ) k η C

lemma initial_of_bound (hf : Puiseux f) (hβ : 1 < β)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), |f x| ≤ x^(β:ℝ)) : InitialHeight f := by
  have ht := higher_contact (f := fun _ => 0) (g := f) (c := 1) hβ (by simpa using h)
  exact ⟨hf,by simpa using ht⟩

lemma InitialHeight.shift (h : InitialHeight f) (hk : 1 < k) (a : ℝ) :
    InitialHeight (Study.shift f k a) := by
  have hp := Puiseux.power (zero_lt_one.trans hk)
  have hi := initial_of_bound hp hk (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (abs_of_pos (Real.rpow_pos_of_pos hx _)).le)
  refine ⟨shift_puiseux h.1 (zero_lt_one.trans hk) a,?_⟩
  simpa only [Study.shift,add_div,mul_div_assoc,mul_zero,add_zero] using
    h.2.add (hi.2.const_mul a)

theorem Neutral.ray (hn : A.Neutral f) (ha : A.Valid X) (hf : Puiseux f)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall)
    (hb : A.Bracket β) : A.RayBound := by
  have hi := initial_of_bound hf hb.1 (hn.bound ha hf hb)
  rcases hn.dichotomy ha hf ho hX hfail with h|⟨k,hh⟩
  · exact .inl ⟨f,hi,h⟩
  have hk := hb.1.trans_le (hh.ge_bracket ha hf hn ho hX hfail hb)
  have hk' := zero_lt_one.trans hk
  obtain ⟨a,b,h₁,h₂,h₃,hl,hu⟩ := hh.interval ha hf hn ho hX hfail hk'
  obtain ⟨η,C,hη,hC,hc⟩ := hh.control ha hf ho hX hfail hk' h₁ h₂ h₃ hl hu
  refine .inr ⟨_,hi.shift hk a,k,hk,b-a,η,C,sub_pos.mpr h₃,hη,hC,?_⟩
  intro θ hθ
  rw [show shift (shift f k a) k θ = shift f k (a+θ) from
    funext fun x => by unfold shift; ring]
  exact hc _ ⟨le_add_of_nonneg_right hθ.1,by linarith [hθ.2]⟩

end Study
end System
end STLC3
