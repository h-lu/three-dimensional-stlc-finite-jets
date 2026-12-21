/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualDirections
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

namespace Normalized
variable (h : A.Normalized F w t L) (D₀ : C.Model w t L i)
include h

lemma motion (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), z.1 ≠ 0 → A.Solves (C.field i) z →
      fractionDr (A.pos F w t L) z =
        (A.τ z.1 / z.1^(V.δ w i)) • PlaneWeight.H t z.1 (D₀.field (z.1,A.pos F w t L z)) := by
  have ht := continuousAt_fst.prodMk_nhds (h.pos_an hr).continuousAt
  filter_upwards [h.d_pos hr,h.chart hr,ht.eventually (D₀.equation (h.hz _ hr))] with z hd he hu hs ha
  apply w.D_injective t L hs
  rw [hd ha.state,ha.loc,map_smul,w.D_comp h.time,hu,he,smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ hs)]

lemma adjoint (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), z.1 ≠ 0 → A.Solves (C.field i) z → ∀ v : Space,
      dot3 (fractionDr (A.cov F w L) z) v =
        -((A.τ z.1 / z.1^(V.δ w i)) * dot3 (A.cov F w L z)
          (fderiv ℝ D₀.field (z.1,A.pos F w t L z) (0,PlaneWeight.H t z.1 v))) := by
  have ht := continuousAt_fst.prodMk_nhds (h.pos_an hr).continuousAt
  have hw := (w.zoom_an t L _).continuousAt.tendsto.comp ht
  rw [w.zoom_zero (w.ypos.trans_le h.size) (h.hz _ hr)] at hw
  filter_upwards [h.d_cov hr,h.chart hr,h.row hr,
    ht.eventually (D₀.variation (h.hz _ hr) h.time),hw.eventually (C.vector_an i).eventually_analyticAt]
    with z hd he hu hv hy hs ha v
  change AnalyticAt ℝ (C.vector i) (w.D t L z.1 (A.pos F w t L z)) at hy
  rw [he] at hy
  apply mul_left_cancel₀ (pow_ne_zero L hs)
  rw [← hd ha.dual,ha.row hy,mul_neg,mul_left_comm (z.1^L),← hu,hv,he,
    map_smul,map_smul,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hs)]

end Normalized
end Transport.Sheet

end STLC3
