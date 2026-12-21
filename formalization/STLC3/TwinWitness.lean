/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

structure Witness (D : Channel F X i) (V : Channel F X j) (C : ℝ) (Q : ℝ → State) : Prop where
  limit : Tendsto Q (𝓝[>] 0) (𝓝 0)
  positive : 1 < C
  long : Dial (D.Y.T ∘ Q)
  left : Dial (D.Y.A ∘ Q)
  right : Dial (V.Y.A ∘ Q)
  first : ∀ᶠ s in 𝓝[>] (0:ℝ), |D.Y.Z (Q s)| < C*D.Y.A (Q s)
  second : ∀ᶠ s in 𝓝[>] (0:ℝ), |V.Y.Z (Q s)| < C*V.Y.A (Q s)

lemma Witness.swap (w : Witness D V C Q) (h : Twin D V) :
    Witness V D C Q :=
  ⟨w.limit,w.positive,h.same ▸ w.long,w.right,w.left,w.second,w.first⟩

lemma Witness.side (w : Witness D V C Q) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < total D V (Q s) ∧
      max |D.Y.A (Q s)| |D.Y.Z (Q s)| ≤ C * total D V (Q s) ∧
      |gap D V (Q s)| ≤ C * total D V (Q s) := by
  filter_upwards [w.left.positive,w.right.positive,w.first,w.second] with s h₁ h₂ he hf
  simp only [Function.comp_apply] at h₁ h₂
  have hc := zero_le_one.trans w.positive.le
  have ht := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂.le :
    D.Y.A (Q s) ≤ total D V (Q s)) hc
  refine ⟨add_pos h₁ h₂,max_le ?_ (he.le.trans ht),?_⟩
  · rw [abs_of_pos h₁]
    exact (le_mul_of_one_le_left h₁.le w.positive.le).trans ht
  rw [total,mul_add]
  exact (abs_sub _ _).trans (add_le_add he.le hf.le)

lemma Witness.compare (w : Witness D V C Q) (ha : AnalyticAt ℝ f 0)
    (hz : fderiv ℝ f 0 = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      |f (Q s)-f (D.core (D.Y.T (Q s)))| ≤ total D V (Q s)/2 := by
  have hc := zero_lt_one.trans w.positive
  filter_upwards [w.side,w.limit.eventually (D.slow ha hz (1/2/C) (by positivity))]
    with s h hh
  refine hh.trans ((mul_le_mul_of_nonneg_left h.2.1 (by positivity : 0 ≤ 1/2/C)).trans ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  linarith

lemma Witness.core (w : Witness D V C Q) (h : Twin D V) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < total D V (D.core x) ∧
      |gap D V (D.core x)| ≤ (2*C+1)*total D V (D.core x) := by
  obtain ⟨φ,hφ⟩ := w.long.reindex
  have ht := w.compare (total_analytic D V) h.total_slow
  have hg := w.compare (gap_analytic D V) (gap_slow D V)
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < total D V (D.core (D.Y.T (Q s))) ∧
      |gap D V (D.core (D.Y.T (Q s)))| ≤ (2*C+1)*total D V (D.core (D.Y.T (Q s))) := by
    filter_upwards [w.side,ht,hg] with s hs ht hg
    have hb : total D V (Q s) ≤ 2*total D V (D.core (D.Y.T (Q s))) := by
      linarith only [(abs_le.mp ht).2]
    have hc := mul_le_mul_of_nonneg_left hb (zero_le_one.trans w.positive.le)
    refine ⟨by linarith [hs.1],?_⟩
    rw [abs_le] at hg ⊢
    have hy := abs_le.mp hs.2.2
    constructor <;> linarith
  filter_upwards [hφ.near.eventually hh,hφ.hit] with x hx he
  rw [Function.comp_apply] at he
  rwa [he] at hx

end Twin
end MonotoneChart
end STLC3
