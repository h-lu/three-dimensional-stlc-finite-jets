/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

namespace Active
variable (h : S.Active C i M T)
include h


lemma slow_charge (hi : X.vertex i 0 = 0) :
    T ≲ₐ |S.size V i|+(|S.y|+|S.z|) := by
  have hf := (h.toBasic.axis_bounds C h.ready i).1
  have hy : S.y ≲ₐ |S.size V i|+(|S.y|+|S.z|) :=
    (left_abs _ _).trans (last (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  apply Dominated.remove_left _ h.xp.ne'
  apply h.crossing.trans
  rw [spin,mul_comm S.dy]
  exact (h.toBasic.xrate.1.mul hf).sub
    ((h.toBasic.vx_slow C hi).mul (h.toBasic.yrate.1.trans hy))

lemma slow_entry (hi : X.vertex i 0 = 0) (hl : S.Low M)
    (hy : S.y ≲ₐ R) (hs : S.size V i ≲ₐ R) :
    T ≲ₐ R ∧ S.z ≲ₐ R := by
  have hb : T ≲ₐ |R| + |S.z| :=
    (h.slow_charge hi).trans ((Dominated.abs_left.mpr (hs.trans (left_abs _ _))).add
      (abs_sum (hy.trans (left_abs _ _)) (right_abs _ _)))
  have ht := (SmallTail.shift hl hy).absorb h.price hb
  exact ⟨ht,SmallTail.bound hl hy (h.price.trans ht)⟩

lemma vertical_entry (hi : X.vertex i 0 = 0) (hl : S.Low M) (ho : V.order i = some k)
    (hy : S.y ≪ₐ S.x^k) : T ≲ₐ S.x^k ∧ S.z ≪ₐ S.x^k := by
  have ht := (h.slow_entry hi hl hy.weak (by rw [size,ho,AxisChoice.size_some])).1
  exact ⟨ht,SmallTail.small hl hy (h.price.trans ht)⟩

end Active
end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}


structure Active (D : Leg) (C : Lens V) (i : Label m) (M T : Value tiny) : Prop
    extends D.Motion (C.vector i) where
  point : ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).Active C i M T

def HClass (D : Leg) (V : View H) (i : Label m) :=
  X.vertex i 0 ≠ 0 ∧ ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).x*(D.spot r).size V i ≪ₐ (D.spot r).y
def VClass (D : Leg) (V : View H) (i : Label m) (k : ℕ) :=
  V.order i = some k ∧ ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).y ≪ₐ (D.spot r).x^k ∧
    (X.vertex i 0 ≠ 0 → (D.spot r).y ≪ₐ (D.spot r).x*(D.spot r).x^k)
def SClass (D : Leg) (V : View H) (i : Label m) :=
  X.vertex i 0 = 0 ∧ ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).size V i ≪ₐ (D.spot r).y

end Leg
end FastSector

end STLC3
