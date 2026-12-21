/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentDominance
import Mathlib.Tactic.Module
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

/-- A transverse error multiplied by the longitudinal component of
the tangent. No division is required, even for very small velocities. -/
def skew (L : Axis) (j w : State) := L j • w - L w • j

namespace Skew
variable {L : Axis} {v w j t : State} {A B : Matrix}

lemma swap (L : Axis) (j w : State) : skew L w j = -skew L j w := by
  simp [skew]

lemma add_first (L : Axis) (v w j : State) : skew L (v+w) j = skew L v j+skew L w j := by
  simp only [skew,map_add]
  module

lemma add_last (L : Axis) (v w j : State) : skew L j (v+w) = skew L j v+skew L j w := by
  simp only [skew,map_add]
  module

lemma smul_first (L : Axis) (c : ℝ) (v w : State) : skew L (c • v) w = c • skew L v w := by
  simp only [skew,map_smul,smul_eq_mul]
  module

lemma vector (L : Axis) (v w j : State) :
    L j • skew L v w = L v • skew L j w - L w • skew L j v := by
  unfold skew
  module

lemma field (L : Axis) (j w : State) (A : Matrix) :
    L j • (skew L (A j) w + skew L j (A w)) =
      skew L (A j) (skew L j w) + skew L j (A (skew L j w)) := by
  simp only [skew,map_sub,map_smul,smul_eq_mul]
  module

/-- In the bracket, the terms involving the second derivative of
the position cancel against the derivative of the transverse errors. -/
lemma commutator (L : Axis) (j t v w : State) (A B : Matrix) :
    L j • skew L j (B v - A w) =
      (L v • (skew L t w + skew L j (B j)) - L w • (skew L t v + skew L j (A j))) -
      skew L t (skew L v w) + skew L j (B (skew L j v)-A (skew L j w)) := by
  simp only [skew,map_sub,map_smul,smul_eq_mul]
  module

lemma travel (L : Axis) (j v w : State) (A B : Matrix) (ω : ℝ) :
    skew L (A j+ω • v) w + skew L j (B v) =
      (skew L (A j) w + skew L j (A w)) + skew L j (B v-A w) + ω • skew L v w := by
  simp only [skew,map_sub,map_add,map_smul,smul_eq_mul]
  module

lemma project (F : Frame) (e j w : State) :
    F.P (skew (area F e) j w) = -area F j w • F.P e := by
  rw [skew,map_sub,map_smul,map_smul]
  have he := det_rebuild (F.P e) (F.P j) (F.P w)
  rw [area_eq,area_eq,area_eq,he]
  module

end Skew
end Transport
end STLC3
