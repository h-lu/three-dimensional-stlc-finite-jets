/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight
variable {m : ℕ} {X₀ : System m} {H₀ : Fan F X₀} {V : View H₀} {C : Lens V}
    {i : Label m} {s : ℝ}
open Tame.OnStrip
variable {T : ℝ}

lemma tendsto_apply {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → E →L[ℝ] G} {g : ℝ → E} {v : E} {a : E →L[ℝ] G}
    (hf : Tendsto f (tiny : Filter ℝ) (𝓝 a)) (hg : Tendsto g (tiny : Filter ℝ) (𝓝 v)) :
    Tendsto (fun s => f s (g s)) (tiny : Filter ℝ) (𝓝 (a v)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hf.prodMk_nhds hg)

lemma tendsto_dot {f g : ℝ → Space} {v u : Space}
    (hf : Tendsto f (tiny : Filter ℝ) (𝓝 u)) (hg : Tendsto g (tiny : Filter ℝ) (𝓝 v)) :
    Tendsto (fun s => dot3 (f s) (g s)) (tiny : Filter ℝ) (𝓝 (dot3 u v)) :=
  (dot3_cont.tendsto _).comp (hf.prodMk_nhds hg)

lemma fraction_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Domain → E} (hg : AnalyticAt ℝ g (0,r)) :
    Tendsto (fun s => fractionDr g (s,r)) (tiny : Filter ℝ) (𝓝 (fractionDr g (0,r))) :=
  tendsto_apply (hg.fderiv.continuousAt.tendsto.comp (tiny_limit.prodMk_nhds tendsto_const_nhds))
    tendsto_const_nhds

lemma fixed_limit (r : ℝ) :
    Tendsto (fun s => (s,r)) (tiny : Filter ℝ) (𝓝 (0,r)) :=
  tiny_limit.prodMk_nhds tendsto_const_nhds

namespace Normalized
variable (h : A.Normalized F w t L) (D₀ : C.Model w t L i)
include h

lemma along_pos (hr : r ∈ Icc (0:ℝ) 1) :
    Tendsto (fun s => (s,A.pos F w t L (s,r))) (tiny : Filter ℝ)
      (𝓝 (0,A.pos F w t L (0,r))) :=
  tiny_limit.prodMk_nhds ((h.pos_an hr).continuousAt.tendsto.comp (fixed_limit r))

lemma along_cov (hr : r ∈ Icc (0:ℝ) 1) :
    Tendsto (fun s => A.cov F w L (s,r)) (tiny : Filter ℝ) (𝓝 (A.cov F w L (0,r))) :=
  (h.cov_an hr).continuousAt.tendsto.comp (fixed_limit r)

lemma along_field (hr : r ∈ Icc (0:ℝ) 1) :
    Tendsto (fun s => D₀.field (s,A.pos F w t L (s,r))) (tiny : Filter ℝ)
      (𝓝 (D₀.limit (A.pos F w t L (0,r)))) :=
  (D₀.analytic (h.hz _ hr)).continuousAt.tendsto.comp (h.along_pos hr)

lemma along_variation (hr : r ∈ Icc (0:ℝ) 1) (v : Space) :
    Tendsto (fun s => fderiv ℝ D₀.field (s,A.pos F w t L (s,r)) (0,PlaneWeight.H t s v))
      (tiny : Filter ℝ)
      (𝓝 (fderiv ℝ D₀.limit (A.pos F w t L (0,r)) (PlaneWeight.H t 0 v))) := by
  rw [D₀.d_limit (h.hz _ hr)]
  exact tendsto_apply ((D₀.analytic (h.hz _ hr)).fderiv.continuousAt.tendsto.comp (h.along_pos hr))
    (tendsto_const_nhds.prodMk_nhds (tendsto_apply
      ((H_an t 0).continuousAt.tendsto.comp tiny_limit) tendsto_const_nhds))

end Normalized
end Transport.Sheet

end STLC3
