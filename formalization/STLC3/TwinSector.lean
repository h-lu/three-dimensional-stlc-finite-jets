/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OpposedReverse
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
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}


variable {c e : ℝ}

lemma Twin.positive (h : Twin D V) (ha : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (hq : Tendsto Q (𝓝[>] 0) (𝓝 0)) (hc : 1 < C)
    (hu : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ D.Y.T (Q s))
    (ht : Dial (D.Y.A ∘ Q)) (hb : Dial (V.Y.A ∘ Q))
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), |D.Y.Z (Q s)| < C * D.Y.A (Q s)) :
    Dial (D.Y.T ∘ Q) := by
  have hp := zero_lt_one.trans hc
  have hf := D.slow (Twin.total_analytic D V) h.total_slow (1/C) (by positivity)
  refine ⟨D.Y.time.comp_of_eq ha hz,by simp [hz,D.Y.base.1],?_⟩
  filter_upwards [hu,ht.positive,hb.positive,he,hq.eventually hf] with s hu ht hb he hf
  simp only [Function.comp_apply] at ht hb ⊢
  refine hu.lt_of_ne fun h₀ => ?_
  simp only [← h₀,Channel.core_zero,Twin.total,D.Y.base.2.1,V.Y.base.2.1,
    add_zero,sub_zero] at hf
  have hm : max |D.Y.A (Q s)| |D.Y.Z (Q s)| ≤ C*D.Y.A (Q s) := by
    rw [abs_of_pos ht]
    exact max_le (le_mul_of_one_le_left ht.le hc.le) he.le
  have hh := (le_abs_self _).trans (hf.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  linarith

def Sector (F : Frame) (X : System m) (i : Label m) (W : State) (Q : ℝ → State) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < area F W (X.vertex i 0) * area F (radial Q s) (X.vertex i (Q s))

lemma Opposed.choose_side (h : Opposed F X i j Q b) (ha : Apart F (X.vertex i 0) W)
    (hf : F.Z (X.vertex i 0) = 0) :
    Sector F X i W Q ∨ Sector F X i (-W) Q := by
  obtain ⟨O⟩ := h.left
  obtain ⟨U⟩ := Anchor.exists_of_fast ha hf
  have ht := U.time.comp_of_eq O.arc O.start
  rcases one.dichotomy (one.const 0) (from_analytic ht).known with hp|hp
  · left
    filter_upwards [hp,O.sign U] with s hp hs
    rw [mul_right_comm] at hs
    exact pos_of_mul_pos_left hs hp
  right
  filter_upwards [hp,O.sign U] with s hp hs
  rw [mul_right_comm] at hs
  have hl := neg_of_mul_pos_left hs hp.le
  rw [show area F (-W) (X.vertex i 0) = -area F W (X.vertex i 0) by
        simpa using area_parallel F (X.vertex i 0) W 1,neg_mul]
  exact neg_pos.mpr hl

lemma Sector.dials (hh : Sector F X i W Q) (h : Opposed F X i j Q b)
    (hc : 0 < c) (he : X.vertex j 0 = c • X.vertex i 0)
    (U : Anchor F X i W) (V : Anchor F X j (-W)) :
    Dial (U.T ∘ Q) ∧ Dial (V.T ∘ Q) := by
  obtain ⟨O⟩ := h.left
  obtain ⟨O'⟩ := h.right
  have ht := U.time.comp_of_eq O.arc O.start
  have ha := V.time.comp_of_eq O.arc O.start
  refine ⟨⟨ht,by simp [O.start,U.time₀],?_⟩,⟨ha,by simp [O.start,V.time₀],?_⟩⟩
  · filter_upwards [hh,O.sign U] with s hp hs
    rw [mul_right_comm] at hs
    exact pos_of_mul_pos_right hs hp.le
  filter_upwards [hh,O.sign U,O'.sign V,h.cross] with s hp hs hv hx
  rw [he,area_parallel,mul_assoc,mul_assoc] at hv
  have hv' := pos_of_mul_pos_right hv hc.le
  rw [← mul_assoc] at hv'
  have hh := signs hs hv' hx
  rw [mul_right_comm] at hs
  exact pos_of_mul_pos_right hh (pos_of_mul_pos_right hs hp.le).le

end MonotoneChart
end STLC3
