/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

namespace Box
variable (D : Box U a)
open Tame.Preparation Scale

variable (G : Box U b) {n : ℕ} {β : ℝ} {e : Space}


lemma by_columns (hp : AnalyticAt ℝ p 0) :
    ∃ Y Z : State → ℝ, AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧
      Y 0 = D.col p (0,1,0) 0 ∧ Z 0 = D.col p (0,0,1) 0 ∧
      ∀ᶠ q in 𝓝 0, p q - p (D.D.core (D.D.Y.T q)) = D.D.Y.A q * Y q + D.D.Y.Z q * Z q := by
  obtain ⟨J,hJ,h₀,he⟩ := Average.factor (hp.comp_of_eq D.D.inv.regular D.D.inv.zero)
  let W := fun q => (D.D.Y.read q, (D.D.Y.T q,(0:ℝ),(0:ℝ)))
  have hw : AnalyticAt ℝ W 0 := D.D.Y.analytic.prod
    (D.D.Y.time.prod (analyticAt_const.prod analyticAt_const))
  have hz : W 0 = 0 := by simp [W,D.D.Y.base.1]
  have hj := hJ.comp_of_eq hw hz
  have ho (e : Space) : J (W 0) e = D.col p e 0 := by
    have hd := D.D.inv.regular.differentiableAt.hasFDerivAt
    have hh : DifferentiableAt ℝ p (D.D.I 0) := by rw [D.D.inv.zero]; exact hp.differentiableAt
    rw [hz,h₀,(hh.hasFDerivAt.comp 0 hd).fderiv,D.D.inv.zero,col,
      D.D.core_zero,D.D.Y.zero]
    rfl
  refine ⟨fun q => J (W q) (0,1,0),fun q => J (W q) (0,0,1),analytic_eval hj analyticAt_const,
    analytic_eval hj analyticAt_const,ho _,ho _,?_⟩
  have ht := hw.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually he,D.D.inv.reverse] with q hh hi
  have hm : (W q).1 - (W q).2 = (0,D.D.Y.A q,D.D.Y.Z q) := by
    ext <;> simp [W,Coordinates.read]
  rw [hm,gradient_eval,zero_mul,zero_add] at hh
  change p (D.D.I (D.D.Y.read q)) - p (D.D.core (D.D.Y.T q)) = _ at hh
  rwa [hi] at hh

end Box
end FastSector
end STLC3
