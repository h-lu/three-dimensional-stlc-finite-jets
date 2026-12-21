/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleLeading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Preparation
variable {p u : ℝ → ℝ} {c : ℝ} {k : ℕ} {M x y : Value tiny}


lemma mag_triple {q : ℝ → MonotoneChart.Space}
    (hx : along tiny (fun s => (q s).1) ≲ₐ M)
    (hy : along tiny (fun s => (q s).2.1) ≲ₐ M)
    (hz : along tiny (fun s => (q s).2.2) ≲ₐ M) : mag tiny q ≲ₐ M := by
  have he : mag tiny q ≤ |along tiny (fun s => (q s).1)| +
      (|along tiny (fun s => (q s).2.1)| + |along tiny (fun s => (q s).2.2)|) := by
    rw [mag,← along_abs,← along_abs,← along_abs,← along_add,← along_add,along_le]
    filter_upwards with s
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))).trans
        (le_add_of_nonneg_left (abs_nonneg _)))
  exact (below (mag_nn _ _) he).trans ((Dominated.abs_left.mpr hx).add (abs_sum hy hz))

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

namespace Basic
variable (h : S.Basic)
include h

lemma dxp : 0 < S.dx := analytic_rising h.x_an (by rw [h.origin]; rfl) h.xp
lemma dyp : 0 < S.dy := analytic_rising h.y_an (by rw [h.origin]; rfl) h.yp

lemma norm : mag tiny S.q ≲ₐ S.x := mag_triple (same _) h.narrow.weak h.height
lemma bx : S.px ≲ₐ 1 := by
  have he := mag_limit (continuous_fst.tendsto _ |>.comp (h.dual.continuousAt.tendsto.comp tiny_limit))
  rwa [mag_real,Dominated.abs_left] at he
lemma by' : S.py ≲ₐ 1 := by
  have he := mag_limit ((continuous_fst.comp continuous_snd).tendsto _ |>.comp
    (h.dual.continuousAt.tendsto.comp tiny_limit))
  rwa [mag_real,Dominated.abs_left] at he
lemma unit : S.pz ∼ₐ 1 := by
  have ht := (continuous_snd.comp continuous_snd).tendsto (S.p 0)
  rw [Function.comp_apply,h.vertical] at ht
  exact scalar_equiv (ht.comp (h.dual.continuousAt.tendsto.comp tiny_limit)) one_ne_zero

variable {f : Space → ℝ}
lemma value (hf : AnalyticAt ℝ f 0) : S.eval f - scalar tiny (f 0) ≪ₐ 1 :=
  scalar_limit (hf.continuousAt.tendsto.comp h.tends)

lemma majorant (hf : AnalyticAt ℝ f 0) : S.eval f ≲ₐ 1 :=
  add_diff (h.value hf).weak (scalar_size _ _)

lemma zero (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) : S.eval f ≲ₐ S.x := by
  have ht : Tendsto (fun _ : ℝ => (0:Space)) (tiny : Filter ℝ) (𝓝 0) := tendsto_const_nhds
  have hh := analytic_diff hf h.tends ht (M := S.x) (by simpa using h.norm)
  simpa only [mag_real,hz,sub_zero,Dominated.abs_left] using! hh

lemma off (hf : AnalyticAt ℝ f 0) :
    S.eval f - along tiny (fun s => f ((S.q s).1,0)) ≲ₐ |S.y|+|S.z| := by
  have hp : Tendsto (fun s => ((S.q s).1,(0:ℝ × ℝ))) (tiny : Filter ℝ) (𝓝 0) :=
    (continuous_fst.tendsto _ |>.comp h.tends).prodMk_nhds tendsto_const_nhds
  have hd := analytic_diff hf h.tends hp (M := |S.y|+|S.z|)
    (mag_triple (by simp) (by simpa using! left_abs S.y S.z) (by simpa using! right_abs S.y S.z))
  rwa [mag_real,along_sub,Dominated.abs_left] at hd

end Basic
end Spot
end FastSector

end STLC3
