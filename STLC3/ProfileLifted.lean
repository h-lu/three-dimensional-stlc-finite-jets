/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileTravel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

variable {R R' : Move} {Z : Axis} {μ δ δ' : ℝ} {ι : Type} {V : Ultrafilter ι} {D : Duo X}
    {J : ι → Space → State} {W : ι → Row} {scale height d : ι → ℝ}
    {Q : ι → ℝ → State}

/-- The small-radius consequence of (su) for an arbitrary
neighbourhood of the centre in scaled graph coordinates. -/
def Short (V : Ultrafilter ι) (R : Move) (e : State) (Q : ι → ℝ → State) (d : ι → ℝ) :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ τ in 𝓝[>] (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in V,
    ∃ s t : ℝ, |s| < δ ∧ |t| < δ ∧ Hit (R.many 3) τ e ε (c*d i) (Q i s) (Q i t)

theorem Duo.Embeds.lift (h : Duo.Embeds V D J W e scale height)
    (hl : ∀ z, D.test plain z → R z) (hm : ∀ z, D.test M z → R z)
    (ho : Outcome V W M d) :
    Short V R e (fun i => Duo.arc (J i) (W i)) (fun i => height i*d i) := by
  intro ε δ hε hδ
  obtain ⟨r₀,hr₀,hj⟩ := Duo.join hl hm e hε
  obtain ⟨r₁,η₁,hr₁,hη₁,h₁⟩ := D.enables plain e (show 0 < ε/4 by linarith)
  obtain ⟨r₂,η₂,hr₂,hη₂,h₂⟩ := D.enables M e (show 0 < ε/4 by linarith)
  let r := min r₀ (min r₁ r₂)
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  let ζ := min η₁ η₂/2
  have hζ : 0 < ζ := half_pos (lt_min hη₁ hη₂)
  obtain ⟨δ',B,hδ',hB,hD⟩ := h r ζ hr hζ
  let η := ζ/B
  have hη := div_pos hζ hB
  have he : ζ+η*B = min η₁ η₂ := by
    dsimp [η]
    rw [div_mul_cancel₀ _ hB.ne']
    unfold ζ
    ring
  obtain ⟨C,_,hw⟩ := ho _ (lt_min hδ' hδ)
  let K := max 1 (max 1 C*B)
  have hk : 1 ≤ K := le_max_left _ _
  have hK := zero_lt_one.trans_le hk
  filter_upwards [self_mem_nhdsWithin,hj,h₁,h₂] with τ ht hj h₁ h₂
  obtain ⟨c,hc,hh⟩ := hw η (τ/K) hη (div_pos ht hK)
  have H₁ := h₁.mono (show r ≤ r₁ from (min_le_right _ _).trans (min_le_left _ _))
    (show ζ+η*B ≤ η₁ by rw [he]; exact min_le_left _ _)
  have H₂ := h₂.mono (show r ≤ r₂ from (min_le_right _ _).trans (min_le_right _ _))
    (show ζ+η*B ≤ η₂ by rw [he]; exact min_le_right _ _)
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,hD] with i hi hi'
  obtain ⟨s,t,hs,ht,hh⟩ := (hi'.restrict (min_le_left δ' δ)).travel H₁ H₂ hj
    (min_le_left _ _) hk (le_max_right _ _) (le_of_eq (mul_div_cancel₀ _ hK.ne')) hi
  rw [mul_left_comm] at hh
  exact ⟨s,t,(lt_min_iff.mp hs).2,(lt_min_iff.mp ht).2,hh⟩

end Comparison
end STLC3
