/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TiltGain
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

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

lemma Dial.increasing (h : Dial T) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), StrictMonoOn T (Icc 0 d) := by
  obtain ⟨_,_,hc,hk⟩ := Param.positive_lead h.analytic h.positive
  exact hk.increasing (hk.positive_degree hc.ne' h.zero) hc

lemma Dial.ratio (h : Dial T) (ha : AnalyticAt ℝ Z 0) (hz : Z 0 = 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), |Z s| < C*T s) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d, |Z u-Z v| ≤ C*|T u-T v| := by
  have h₁ : Dial (fun t => C*T t + Z t) := by
    refine ⟨(analyticAt_const.fun_mul h.analytic).fun_add ha,by simp [h.zero,hz],?_⟩
    filter_upwards [he] with s hs
    exact neg_lt_iff_pos_add'.mp (abs_lt.mp hs).1
  have h₂ : Dial (fun t => C*T t - Z t) :=
    ⟨(analyticAt_const.fun_mul h.analytic).fun_sub ha,by simp [h.zero,hz],
      he.mono fun _ hs => sub_pos.mpr (abs_lt.mp hs).2⟩
  filter_upwards [h.increasing,h₁.increasing,h₂.increasing] with d hh h₁ h₂ u hu v hv
  rcases le_total u v with huv|huv
  · rw [abs_sub_comm,abs_sub_comm (T u),abs_of_nonneg (sub_nonneg.mpr (hh.monotoneOn hu hv huv))]
    exact abs_le.mpr (by constructor <;> linarith [h₁.monotoneOn hu hv huv,h₂.monotoneOn hu hv huv])
  rw [abs_of_nonneg (sub_nonneg.mpr (hh.monotoneOn hv hu huv))]
  exact abs_le.mpr (by constructor <;> linarith [h₁.monotoneOn hv hu huv,h₂.monotoneOn hv hu huv])

lemma Dial.sum_diff (ht : Dial T) (ha : Dial A) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u ∈ Icc 0 d, ∀ v ∈ Icc 0 d,
      |T u-T v| ≤ |(T u + A u)-(T v + A v)| := by
  filter_upwards [ht.increasing,ha.increasing] with d ht ha u hu v hv
  rcases le_total u v with huv|huv
  · rw [abs_sub_comm,abs_sub_comm (T u + A u),abs_of_nonneg (sub_nonneg.mpr (ht.monotoneOn hu hv huv))]
    exact le_trans (by linarith [ha.monotoneOn hu hv huv]) (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr (ht.monotoneOn hv hu huv))]
  exact le_trans (by linarith [ha.monotoneOn hv hu huv]) (le_abs_self _)

end MonotoneChart
end STLC3
