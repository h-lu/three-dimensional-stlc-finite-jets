/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensPrice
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
open Taylor Tame.Radius

def rate (u : Domain → ℝ) (r : ℝ) (s : ℝ) := radial (fun x => u (x,r)) s

lemma loc_delta (ha : AnalyticAt ℝ A.q z) (F : Frame) (d : Domain) :
    fderiv ℝ A.q z d = Box.axes F
      (fderiv ℝ (A.X F) z d,fderiv ℝ (A.Y F) z d,fderiv ℝ (A.Z F) z d) := by
  have ht := (x_an ha F).differentiableAt.hasFDerivAt.prodMk
    ((y_an ha F).differentiableAt.hasFDerivAt.prodMk (z_an ha F).differentiableAt.hasFDerivAt)
  exact DFunLike.congr_fun (((Box.axes F).hasFDerivAt.comp z ht).congr_of_eventuallyEq
    (Eventually.of_forall (A.pos_eq F))).fderiv d

lemma pairing_xyz (ha : AnalyticAt ℝ A.q z) (F : Frame) :
    A.pairing z.1 z = rate (A.X F) z.2 z.1 * A.P F z +
      rate (A.Y F) z.2 z.1 * A.Q F z + rate (A.Z F) z.2 z.1 * A.H F z := by
  rw [pairing,delta,loc_delta ha F,pay3]
  have hx := tangent_radial (x_an ha F)
  have hy := tangent_radial (y_an ha F)
  have hz := tangent_radial (z_an ha F)
  unfold delta at hx hy hz
  rw [hx,hy,hz]
  rfl

def radialArc (u : Domain → ℝ) (r : ℝ) := along tiny (rate u r)

lemma pairing_arc (ha : AnalyticAt ℝ A.q (0,r)) (F : Frame) :
    along tiny (fun s => A.pairing s (s,r)) =
      radialArc (A.X F) r * arc (A.P F) r + radialArc (A.Y F) r * arc (A.Q F) r +
      radialArc (A.Z F) r * arc (A.H F) r := by
  unfold radialArc arc
  rw [← along_mul,← along_mul,← along_mul,← along_add,← along_add,along_eq]
  have ht : Tendsto (fun s => (s,r)) (tiny : Filter ℝ) (𝓝 (0,r)) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually ha.eventually_analyticAt] with s hs
  exact pairing_xyz hs F

lemma slice_an {u : Domain → ℝ} (h : AnalyticAt ℝ u (0,r)) :
    AnalyticAt ℝ (fun s => u (s,r)) 0 :=
  h.comp (f := fun s => (s,r)) (analyticAt_id.prod analyticAt_const)

lemma upper {u : Domain → ℝ} (h : AnalyticAt ℝ u (0,r)) : radialArc u r ≲ₐ arc u r :=
  real_radial (slice_an h)

lemma lower {u : Domain → ℝ} (h : AnalyticAt ℝ u (0,r)) (hz : u (0,r) = 0) :
    arc u r ≲ₐ radialArc u r := real_euler (slice_an h) hz

end Transport.Sheet

end STLC3
