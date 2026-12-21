/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MatchFlow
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


lemma small_factor {α : Type*} {l : Filter α} {u v : α → ℝ}
    (hu : ∀ᶠ y in l, |u y| ≤ C*v y) (hv : Tendsto v l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hu
    (by simpa using hv.const_mul C)

lemma power_shrink {n k : ℕ} (hn : k < n) (hc : 0 < c) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), y^n ≤ c*y^k := by
  filter_upwards [Ioo_mem_nhdsGT one_pos,Ioo_mem_nhdsGT hc] with y hy hh
  exact (pow_le_pow_of_le_one hy.1.le hy.2.le (show k+1 ≤ n from hn)).trans
    (by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_right hh.2.le (pow_pos hy.1 _).le)


namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)


lemma transfer_width (θ : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ f, Flat f → ∀ u : ℝ → ℝ,
      (∀ᶠ y in 𝓝[>] (0:ℝ), |u y| ≤ ρ*y) →
      ∀ᶠ y in 𝓝[>] (0:ℝ), |W.baseY θ (D.line θ f y (u y)) - y| ≤ η*y := by
  obtain ⟨C,hC,he⟩ := D.ordinate_change W θ
  refine ⟨η/C,by positivity,?_⟩
  intro f hf u hu
  have hx := small_factor hu (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds)
  filter_upwards [(grid_tends hf hx).eventually he,hu] with y hh hu
  exact hh.trans ((mul_le_mul_of_nonneg_left hu hC.le).trans_eq (by
    rw [← mul_assoc,mul_div_cancel₀ _ hC.ne']))

def meets (θ : ℝ) (f g : ℝ → ℝ) (P : State → ℝ → Prop) (η ε y x : ℝ) :=
  D.Tile θ f P η y x ε ∧ W.Tile θ g P η y x ε

lemma tile_bound (h : Thin F α P) (hd : D.Resolves θ α) (hw : W.Resolves θ α)
    (hf : Flat f) (hg : Flat g) (hη : 0 < η) (hη' : η < 1) (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| ≤ ρ*y →
      D.meets W θ f g P η (y^(precision n+3)) y x →
      D.meets W θ f g P η (y^(precision n+3)) y (x + kick n y) →
      |D.crossingError W θ f y x| ≤ y^n := by
  obtain ⟨ρ,hρ,he⟩ := D.transfer_width W θ hη
  refine ⟨ρ,hρ,?_⟩
  apply uniform_choice
  · intro u hu
    have hx := small_factor hu (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds)
    have h₁ := he f hf u hu
    have h₂ : ∀ᶠ y in 𝓝[>] (0:ℝ),
        |D.baseY θ (D.tap W θ f n y (u y))-y| ≤ η*y := by
      filter_upwards [D.tap_derivative W θ hf hx n,
        power_shrink (show 1 < n+3 by omega) hη] with y hh hl
      rw [pow_one] at hl
      exact hh.1.trans hl
    have hv := stays_pos hη' ((W.baseY_limit θ).comp (D.line_tends θ hf hx)) h₁
    have hy := stays_pos hη' ((D.baseY_limit θ).comp (D.tap_tends W θ hf hx n)) h₂
    filter_upwards [D.transmit W h hd hw hf hg hx hv n hy,h₁,h₂,self_mem_nhdsWithin]
      with y hh h₁ h₂ hy h₃ h₄
    exact hh (D.tile_at h₃.1 hη hy) (h₃.2 _ h₁) (h₄.2 _ h₁) (h₄.1 _ h₂)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ⟨0,by rw [abs_zero]; exact (mul_pos hρ hy).le⟩

def Remote (X : System m) (t : ℝ) (k : ℕ) (y : ℝ) (p : State) :=
  ∀ q ∈ twoPaths X t, y^k ≤ ‖q-p‖

/-- A common transverse interval for all nearby section parameters.
The relative width of the parameter neighborhood may depend on the arcs. -/
def Overlap (θ : ℝ) (f g : ℝ → ℝ) (P : State → ℝ → Prop)
    (t : ℝ) (l k n : ℕ) :=
  ∃ η ∈ Ioo (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ → ∀ᶠ y in 𝓝[>] (0:ℝ),
    ∃ u v : ℝ, y^l ≤ v-u ∧ ∀ x ∈ Icc u v, |x| ≤ ρ*y ∧
      D.meets W θ f g P η (y^n) y x ∧
      Remote X t k y (D.line θ f y x) ∧ Remote X t k y (W.line θ g y x)

lemma overlap_symm (h : D.Overlap W θ f g P t l k n) : W.Overlap D θ g f P t l k n := by
  obtain ⟨η,hη,he⟩ := h
  refine ⟨η,hη,?_⟩
  intro ρ hρ
  filter_upwards [he ρ hρ] with y hy
  obtain ⟨u,v,hb,hc⟩ := hy
  refine ⟨u,v,hb,?_⟩
  intro x hx
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc x hx
  exact ⟨h₀,⟨h₁.2,h₁.1⟩,h₃,h₂⟩

end Transit

end Cut
end System
end STLC3
