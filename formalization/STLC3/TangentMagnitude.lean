/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
open Tame.Preparation
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : ℝ → E} {x : E} {k n : ℕ} {M N : Value tiny}

variable {p : E → H} {u : E → ℝ}

lemma mag_tangent (ha : DifferentiableAt ℝ p 0)
    (ht : Tendsto f (tiny : Filter ℝ) (𝓝 0)) :
    mag tiny (fun s => p (f s) - p 0 - fderiv ℝ p 0 (f s)) ≪ₐ mag tiny f := by
  rw [mag,mag,faint_iff]
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  filter_upwards [ht.eventually (ha.hasFDerivAt.isLittleO.bound (inv_pos.mpr hn'))] with s hs
  simp only [sub_zero] at hs
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  exact (le_inv_mul_iff₀ hn').mp hs

lemma mag_origin (ha : DifferentiableAt ℝ p 0)
    (ht : Tendsto f (tiny : Filter ℝ) (𝓝 0)) :
    mag tiny (fun s => p (f s) - p 0) ≲ₐ mag tiny f :=
  (mag_triangle _ (fun s => fderiv ℝ p 0 (f s))).take
    (fixed_map _ (same _)) (mag_tangent ha ht).weak

lemma mag_vanish (ha : DifferentiableAt ℝ p 0) (hz : p 0 = 0)
    (ht : Tendsto f (tiny : Filter ℝ) (𝓝 0)) : mag tiny (p ∘ f) ≲ₐ mag tiny f := by
  simpa only [hz,sub_zero,Function.comp_def] using mag_origin ha ht

lemma tangent (ha : DifferentiableAt ℝ u 0) (hz : u 0 = 0)
    (ht : Tendsto f (tiny : Filter ℝ) (𝓝 0)) :
    along tiny (u ∘ f) - along tiny (fun s => fderiv ℝ u 0 (f s)) ≪ₐ mag tiny f := by
  have hh := mag_tangent ha ht
  simpa only [hz,sub_zero,mag_real,along_sub,Faint.abs_left,Function.comp_def] using hh

lemma vanishing (ha : DifferentiableAt ℝ u 0) (hz : u 0 = 0)
    (ht : Tendsto f (tiny : Filter ℝ) (𝓝 0)) : along tiny (u ∘ f) ≲ₐ mag tiny f := by
  simpa only [mag_real,Dominated.abs_left] using mag_vanish ha hz ht

end Scale
end STLC3
