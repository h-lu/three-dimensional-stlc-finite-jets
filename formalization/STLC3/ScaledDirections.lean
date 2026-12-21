/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledRow3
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

lemma fraction_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Domain → E}
    (ha : AnalyticAt ℝ g z) :
    HasDerivAt (fun r => g (z.1,r)) (fractionDr g z) z.2 :=
  ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))

def fst3 := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def snd3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def trd3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

lemma pairing_deriv {g : ℝ → Space} {d : Space} (h : HasDerivAt g d r) (v : Space) :
    HasDerivAt (fun x => dot3 (g x) v) (dot3 d v) r :=
  (((fst3.hasFDerivAt.comp_hasDerivAt _ h).const_mul v.1).add
    ((snd3.hasFDerivAt.comp_hasDerivAt _ h).const_mul v.2.1)).add
    ((trd3.hasFDerivAt.comp_hasDerivAt _ h).const_mul v.2.2)

namespace Normalized
variable (h : A.Normalized F w t L)
include h

lemma d_pos (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), AnalyticAt ℝ A.q z →
      w.D t L z.1 (fractionDr (A.pos F w t L) z) = fractionDr (A.loc F) z := by
  filter_upwards [(h.chart hr).eventually_nhds,(h.pos_an hr).eventually_analyticAt] with z he ha hq
  have ht : Tendsto (fun u => (z.1,u)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ((w.D t L z.1).hasFDerivAt.comp_hasDerivAt _ (fraction_at ha)).unique
    ((fraction_at (loc_an hq F)).congr_of_eventuallyEq (ht.eventually he))

lemma d_cov (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), AnalyticAt ℝ A.p z → ∀ v : Space,
      fractionDr A.p z (Box.axes F (w.D 0 L z.1 v)) =
        z.1^L * dot3 (fractionDr (A.cov F w L) z) v := by
  filter_upwards [(h.row hr).eventually_nhds,(h.cov_an hr).eventually_analyticAt]
    with z he ha hp v
  have ht : Tendsto (fun u => (z.1,u)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hd := (pairing_deriv (fraction_at ha) v).const_mul (z.1^L)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Box.axes F (w.D 0 L z.1 v))).hasFDerivAt.comp_hasDerivAt _
    (fraction_at hp)).unique
    (hd.congr_of_eventuallyEq ((ht.eventually he).mono fun _ h => h v))

end Normalized
end Transport.Sheet

end STLC3
