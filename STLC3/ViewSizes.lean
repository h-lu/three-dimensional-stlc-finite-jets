/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorRadius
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

variable {S : Set State}

variable {H : Fan F X} {M : Set (FastLabel F X)}

namespace View
variable (V : View H)
open Fan

open Scale Tame.Preparation
variable {Q : ℝ → State}


def rad (Q : ℝ → State) := Scale.along tiny (V.x ∘ Q)
def width (Q : ℝ → State) := Scale.along tiny (V.y ∘ Q)
def up (Q : ℝ → State) := Scale.along tiny (V.Z₁ ∘ Q)

lemma rad_abs (Q : ℝ → State) : |V.rad Q| = |Scale.along tiny (V.X₁ ∘ Q)| := by
  rw [rad,← along_abs,← along_abs,Scale.along_eq]
  exact Eventually.of_forall fun _ => V.x_abs _

lemma width_abs (Q : ℝ → State) : |V.width Q| = |Scale.along tiny (V.Y₁ ∘ Q)| := by
  rw [width,← along_abs,← along_abs,Scale.along_eq]
  exact Eventually.of_forall fun _ => V.y_abs _

lemma rad_le (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) : V.rad Q ≲ₐ mag tiny Q :=
  vanishing V.first.analytic.differentiableAt V.first.zero ht

lemma width_le (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) : V.width Q ≲ₐ mag tiny Q :=
  vanishing V.second.analytic.differentiableAt V.second.zero ht

lemma up_le (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) : V.up Q ≲ₐ mag tiny Q :=
  vanishing V.box.D.Y.height.differentiableAt V.box.D.Y.base.2.2 ht

lemma rad_small (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) : V.rad Q ≪ₐ 1 :=
  (V.rad_le ht).faint (mag_small.mpr ht)

lemma width_small (ht : Tendsto Q (tiny : Filter ℝ) (𝓝 0)) : V.width Q ≪ₐ 1 :=
  (V.width_le ht).faint (mag_small.mpr ht)

end View
end FastSector
end STLC3
