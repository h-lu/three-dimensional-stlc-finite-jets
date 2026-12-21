/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SkewTangent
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

namespace Skew
variable {L : Axis} {q j t v w : ℝ → State} {V W : Field}
    {r M N : Value tiny} {s : ℝ} {A B : ℝ → Matrix}

structure Curve (L : Axis) (q j : ℝ → State) (r : Value tiny) : Prop where
  analytic : AnalyticAt ℝ q 0
  zero : q 0 = 0
  position : mag tiny q ≲ₐ r
  column : j =ᶠ[tiny] radial q
  tangent : Tangent L j r

structure Aligned (L : Axis) (q j : ℝ → State) (M : Value tiny) (V : Field) : Prop where
  analytic : AnalyticAt ℝ V 0
  zero : V 0 = 0
  error : errorSize L j (fun s => V (q s)) ≲ₐ M

namespace Curve
variable (c : Curve L q j r) (h : Aligned L q j M V)
include c

lemma limit : Tendsto q (tiny : Filter ℝ) (𝓝 0) := by
  simpa only [c.zero,Function.comp_id] using c.analytic.continuousAt.tendsto.comp tiny_limit

lemma second : mag tiny (radial (radial q)) ≲ₐ r :=
  (mag_radial (radial_analytic c.analytic)).trans ((mag_radial c.analytic).trans c.position)

include h

lemma size : mag tiny (fun s => V (q s)) ≲ₐ r :=
  (field_bound c.limit h.analytic h.zero).trans c.position

lemma jacobian : mag tiny (fun s => fderiv ℝ V (q s)) ≲ₐ 1 :=
  mag_limit (h.analytic.fderiv.continuousAt.tendsto.comp c.limit)

lemma euler_error :
    mag tiny (fun s => skew L (radial (radial q) s) (V (q s)) +
      skew L (j s) (fderiv ℝ V (q s) (j s))) ≲ₐ M := by
  have ha : AnalyticAt ℝ (fun s => V (q s)) 0 :=
    (show AnalyticAt ℝ V (q 0) by rw [c.zero]; exact h.analytic).comp c.analytic
  have hd := radial_analytic c.analytic
  have he := mag_radial (Skew.analytic L hd ha)
  have he' : (fun s => skew L (radial q s) (V (q s))) =ᶠ[tiny]
      (fun s => skew L (j s) (V (q s))) :=
    c.column.mono fun s hs => congrArg (fun x => skew L x (V (q s))) hs.symm
  have hu : (fun s => skew L (radial (radial q) s) (V (q s)) +
      skew L (j s) (fderiv ℝ V (q s) (j s))) =ᶠ[tiny]
      radial (fun s => skew L (radial q s) (V (q s))) := by
    filter_upwards [tiny_limit.eventually hd.eventually_analyticAt,
      tiny_limit.eventually ha.eventually_analyticAt,c.column,
      tiny_limit.eventually c.analytic.eventually_analyticAt,c.limit.eventually
        h.analytic.eventually_analyticAt] with s hd ha hh hq hw
    simp only [id_eq] at hd ha hq
    rw [Skew.euler L hd.differentiableAt ha.differentiableAt,
      Skew.compose hq.differentiableAt hw.differentiableAt,hh]
  rw [mag_eq hu]
  rw [mag_eq he'] at he
  exact he.trans h.error

lemma bracket (g : Aligned L q j M W) :
    Aligned L q j M (VectorField.lieBracket ℝ V W) := by
  refine ⟨ad_analytic h.analytic g.analytic 1,?_,c.tangent.brackets c.second
    (c.size h) (c.size g) h.error g.error (c.jacobian h) (c.jacobian g)
    (c.euler_error h) (c.euler_error g)⟩
  change fderiv ℝ W 0 (V 0) - fderiv ℝ V 0 (W 0) = 0
  simp [h.zero,g.zero]

lemma iterates (g : Aligned L q j M W) (k : ℕ) :
    Aligned L q j M (ad V W k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [ad_succ]
    exact c.bracket h ih

end Curve
end Skew
end Transport
end STLC3
