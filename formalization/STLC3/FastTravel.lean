/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleOrder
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


lemma leg_bound (X : System m) (i : Label m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:Transit.Param),
      ‖leg X i z-z.1‖ ≤ C*|z.2| := by
  obtain ⟨G,hG,he,_⟩ := Division.taylor (leg_analytic X i)
  refine ⟨‖G 0‖+1,by positivity,?_⟩
  filter_upwards [he,hG.continuousAt.tendsto.norm.eventually_le_const (lt_add_one _),
    (continuousAt_fst (p := (0:Transit.Param))).tendsto.eventually X.evolve_zero_time]
    with z he hG hz
  have hh : leg X i (z.1,0) = z.1 := hz _
  rw [hh] at he
  rw [he,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right hG (abs_nonneg _)

lemma transit_length (h : X.speed L i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:Transit.Param),
      0 ≤ z.2 → 0 ≤ (L (leg X i z)-L z.1)*X.speed L i ∧
      z.2 ≤ C * |L (leg X i z)-L z.1| := by
  obtain ⟨D⟩ := transit_exists h
  obtain ⟨g,hg,he⟩ := D.speed_limit
  have ht := hg.mul_const (X.speed L i)
  rw [inv_mul_cancel₀ h] at ht
  refine ⟨|(X.speed L i)⁻¹|+1,by positivity,?_⟩
  filter_upwards [ht.eventually_const_lt zero_lt_one,he,
    hg.abs.eventually_le_const (lt_add_one _)] with z ht he hg hz
  constructor
  · have hv := mul_nonneg hz ht.le
    rw [he,mul_comm (g z) (X.speed L i),mul_mul_mul_comm] at hv
    exact nonneg_of_mul_nonneg_left hv (mul_self_pos.mpr (left_ne_zero_of_mul (ne_of_gt ht)))
  rw [← abs_of_nonneg hz,he,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)

lemma transit_travel (h : X.speed L i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:Transit.Param),
      ∀ s ∈ Icc 0 z.2, ‖leg X i (z.1,s)-z.1‖ ≤ C*|L (leg X i z)-L z.1| := by
  obtain ⟨K,hK,hb⟩ := transit_length h
  obtain ⟨C,hC,he⟩ := leg_bound X i
  refine ⟨C*K,mul_pos hC hK,?_⟩
  filter_upwards [down_time he,hb] with z he hb s hs
  have hv := he _ hs
  rw [abs_of_nonneg hs.1] at hv
  rw [mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left (hs.2.trans (hb (hs.1.trans hs.2)).2) hC.le)

def Travels (X : System m) (L : Axis) (i : Label m) (P : State → ℝ → Prop)
    (t : ℝ) (k n : ℕ) (p q : ℝ → State) :=
  X.speed L i ≠ 0 ∧ ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ y in 𝓝[>] (0:ℝ), Flight X i P t k n y (p y) (q y) (u y)

namespace Travels

variable (h : Travels X L i P t k n p' q')

include h

lemma bounds (hp : Tendsto p' (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[>] (0:ℝ),
      0 ≤ (L (q' y)-L (p' y))*X.speed L i ∧
      ‖q' y - p' y‖ ≤ C*|L (q' y)-L (p' y)| := by
  obtain ⟨hi,u,hu,he⟩ := h
  obtain ⟨_,_,hb⟩ := transit_length hi
  obtain ⟨C,hC,hf⟩ := transit_travel hi
  refine ⟨C,hC,?_⟩
  filter_upwards [(hp.prodMk_nhds hu).eventually (hb.and hf),he] with y hh he
  have h₁ := (hh.1 he.pos).1
  have h₂ := hh.2 _ (right_mem_Icc.mpr he.pos)
  simp only [he.end_eq] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Travels

end Cut
end System
end STLC3
