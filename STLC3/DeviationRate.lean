/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetDeviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

namespace Sheet
variable {A : Sheet} {L : Axis} {V W : Field} {z : Domain} {s v : ℝ}
    {M r : Value tiny}

open Skew

variable (c : Skew.Curve L (fun s => A.q (s,v)) (fun s => A.tangentAt (s,v)) r)
    (h : Aligned L (fun s => A.q (s,v)) (fun s => A.tangentAt (s,v)) M V)
    (g : Aligned L (fun s => A.q (s,v)) (fun s => A.tangentAt (s,v)) M W)
    (he : ∀ᶠ s in tiny, A.Solves V (s,v))
    (ht : along tiny A.τ ≪ₐ 1)
include c h g he ht

lemma deviation_small (hr : along tiny (fun s => logRate A.τ (s,v) s) ≲ₐ 1) :
    mag tiny (fun s => fractionDr (A.deviation L W) (s,v)) ≪ₐ M := by
  let q (s : ℝ) := A.q (s,v)
  let j (s : ℝ) := A.tangentAt (s,v)
  let J (s : ℝ) := fderiv ℝ V (q s)
  let T (s : ℝ) := skew L (J s (j s)) (W (q s)) + skew L (j s) (J s (W (q s)))
  let K (s : ℝ) := skew L (j s) (VectorField.lieBracket ℝ V W (q s))
  let Z (s : ℝ) := logRate A.τ (s,v) s • skew L (V (q s)) (W (q s))
  have ht' : mag tiny T ≲ₐ M := c.tangent.push (c.jacobian h) g.error
  have hk : mag tiny K ≲ₐ M := (c.bracket h g).error
  have hz : mag tiny Z ≲ₐ M := by
    have hs := smul_bound hr (c.tangent.pair (c.size h) (c.size g) h.error g.error)
    rwa [one_mul] at hs
  have hd : (fun s => fractionDr (A.deviation L W) (s,v)) =ᶠ[tiny]
      (fun s => A.τ s • (T s+K s+Z s)) := by
    filter_upwards [he,c.limit.eventually g.analytic.eventually_analyticAt] with s hs hw
    rw [hs.deviation_rate L hw,Skew.travel]
    rfl
  rw [mag_eq hd]
  exact smul_small ht (mag_sum (mag_sum ht' hk) hz)

lemma payment_small {N : Value tiny} (hp : mag tiny (fun s => A.p (s,v)) ≲ₐ 1)
    (hj : along tiny (fun s => A.p (s,v) (A.tangentAt (s,v))) ≲ₐ N)
    (hm : M ≲ₐ r*N) :
    mag tiny (fun s => fractionDr (A.payment W) (s,v)) ≪ₐ N := by
  have hg := c.bracket h g
  have hc := c.tangent.price _ hp hj (c.size hg) (hg.error.trans hm)
  have hd : (fun s => fractionDr (A.payment W) (s,v)) =ᶠ[tiny]
      (fun s => A.τ s • A.p (s,v) (VectorField.lieBracket ℝ V W (A.q (s,v)))) := by
    filter_upwards [he,c.limit.eventually g.analytic.eventually_analyticAt] with s hs hw
    exact hs.other_rate hw
  rw [mag_eq hd]
  apply smul_small ht
  rw [mag_real,Dominated.abs_left]
  exact hc

end Sheet
end Transport
end STLC3
