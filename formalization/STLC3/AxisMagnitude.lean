/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArchPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AxisChoice
open Scale Tame.Preparation

def size (o : Option ℕ) (x : Value tiny) := o.elim 0 (fun k => x^k)
@[simp] lemma size_none (x : Value tiny) : size none x = 0 := rfl
@[simp] lemma size_some (n : ℕ) (x : Value tiny) : size (some n) x = x^n := rfl

lemma size_nonneg (o : Option ℕ) {x : Value tiny} (hx : 0 ≤ x) : 0 ≤ size o x := by
  cases o with
  | none => exact le_rfl
  | some n => exact pow_nonneg hx _

lemma size_bound (o : Option ℕ) {x y : Value tiny} (h : x ≲ₐ y) :
    size o x ≲ₐ size o y := by
  cases o with
  | none => exact no_size 0
  | some n => exact h.pow n

end AxisChoice


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

namespace Box
variable (D : Box U a)
open Tame.Preparation Scale

variable (G : Box U b) {n : ℕ} {β : ℝ} {e : Space}

variable {Q : ℝ → State} {o : Option ℕ} {M : Value tiny}


def axisValue (p : State → ℝ) (Q : ℝ → State) :=
  Scale.along tiny ((p ∘ D.D.core) ∘ (D.D.Y.T ∘ Q))

lemma axis_estimate (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0))
    (ho : AxisChoice.Order D.D (corner b) o) :
    let r := Scale.along tiny (D.D.Y.T ∘ Q)
    D.axisValue G.D.Y.A Q ≲ₐ r * AxisChoice.size o r ∧
    r * AxisChoice.size o r ≲ₐ D.axisValue G.D.Y.A Q ∧
    D.axisValue G.D.Y.Z Q ≲ₐ r * AxisChoice.size o r := by
  have hx : Tendsto (D.D.Y.T ∘ Q) (tiny : Filter ℝ) (𝓝 0) := by
    simpa only [D.D.Y.base.1] using D.D.Y.time.continuousAt.tendsto.comp ht
  dsimp only
  cases o with
  | none =>
    have ha : D.axisValue G.D.Y.A Q = 0 := Scale.along_eq.mpr
      (hx.eventually (D.zero_on_core G.D.Y.axis G.D.Y.base.2.1 G.D.axis ho))
    have hz : D.axisValue G.D.Y.Z Q = 0 := Scale.along_eq.mpr
      (hx.eventually (D.zero_on_core G.D.Y.height G.D.Y.base.2.2 G.D.level ho))
    simp [ha,hz]
  | some n =>
    obtain ⟨c,β,hc,ha,hz⟩ := D.separation G ho
    rw [AxisChoice.size_some,← pow_succ']
    exact ⟨eval_size ha hx,eval_unit ha hc hx,eval_size hz hx⟩


lemma off_axis (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) (hp : AnalyticAt ℝ p 0) :
    ∃ y z : Value tiny, y ≲ₐ 1 ∧ z - scalar tiny (D.col p (0,0,1) 0) ≲ₐ mag tiny Q ∧
      Scale.along tiny (p ∘ Q) - D.axisValue p Q =
        Scale.along tiny (D.D.Y.A ∘ Q) * y + Scale.along tiny (D.D.Y.Z ∘ Q) * z := by
  obtain ⟨Y,Z,hY,hZ,_,he,hh⟩ := D.by_columns hp
  refine ⟨Scale.along tiny (Y ∘ Q),Scale.along tiny (Z ∘ Q),?_,?_,?_⟩
  · simpa only [mag_real,Dominated.abs_left] using mag_limit (hY.continuousAt.tendsto.comp ht)
  · simpa only [mag_real,Dominated.abs_left,along_sub,along_const,he,Function.comp_def] using
      mag_origin hZ.differentiableAt ht
  rw [axisValue,← along_mul,← along_mul,← along_add,← along_sub,Scale.along_eq]
  exact ht.eventually hh

lemma off_y (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) :
    ∃ y z : Value tiny, y ≲ₐ 1 ∧ z ≲ₐ mag tiny Q ∧
      Scale.along tiny (G.D.Y.A ∘ Q) - D.axisValue G.D.Y.A Q =
        Scale.along tiny (D.D.Y.A ∘ Q) * y + Scale.along tiny (D.D.Y.Z ∘ Q) * z := by
  obtain ⟨y,z,hy,hz,he⟩ := D.off_axis ht G.D.Y.axis
  rw [D.col_z,G.second.flat,← along_const,along_zero,sub_zero] at hz
  exact ⟨y,z,hy,hz,he⟩

lemma off_z (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) :
    ∃ y z : Value tiny, y ≲ₐ 1 ∧ 1 ≲ₐ z ∧
      Scale.along tiny (G.D.Y.Z ∘ Q) - D.axisValue G.D.Y.Z Q =
        Scale.along tiny (D.D.Y.A ∘ Q) * y + Scale.along tiny (D.D.Y.Z ∘ Q) * z := by
  obtain ⟨y,z,hy,hz,he⟩ := D.off_axis ht G.D.Y.height
  rw [D.col_z,G.D.height.fderiv,Frame.Z_point,← along_const,along_one] at hz
  exact ⟨y,z,hy,(hz.faint (mag_small.mpr ht)).close.2,he⟩

end Box
end FastSector
end STLC3
