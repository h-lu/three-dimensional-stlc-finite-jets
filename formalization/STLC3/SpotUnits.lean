/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RestingGap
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

variable {d e : Value tiny} 


structure Units (S : Spot) (V : View H) (i : Label m) (d : Value tiny) : Prop where
  bounded : d ≲ₐ 1
  axial : d*S.size V i ≲ₐ S.y
  fast : X.vertex i 0 ≠ 0 → d ≲ₐ S.x

lemma Passive.units (h : S.Passive V i) : S.Units V i 1 :=
  ⟨same _,by rw [one_mul]; exact h.2.weak,fun hn => (hn h.1).elim⟩

lemma Role.units {p : Label m × Bool} (h : S.Role V p) (hb : S.Basic) :
    S.Units V p.1 (Lens.timeScale (V := V) p S) :=
  ⟨(h.small hb).weak,h.axis hb,h.radial_cost hb⟩

lemma Units.mono (h : S.Units V i d) (he : e ≲ₐ d) : S.Units V i e :=
  ⟨he.trans h.bounded,(he.mul_right _).trans h.axial,fun hi => he.trans (h.fast hi)⟩

end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d e : Value tiny} 

namespace Units
variable (h : S.Units V i d) (hb : S.Basic)
include h hb


lemma first (C : Lens V) : d*S.vx (C.vector i) ≲ₐ S.x := by
  by_cases hi : X.vertex i 0 = 0
  · exact (h.bounded.bounded _).trans (hb.vx_slow C hi)
  exact (h.fast hi).mul_bound (hb.vx_bound C _)

lemma plane (C : Lens V) (hr : AxisChoice.Ready F X) (hz : d*S.z ≲ₐ S.y) :
    d*S.vy (C.vector i) ≲ₐ S.y ∧ d*S.vz (C.vector i) ≲ₐ S.y := by
  have he : d*(|S.size V i|+(|S.y|+|S.z|)) ≲ₐ S.y := by
    simp only [mul_add]
    exact (Dominated.mul_abs h.axial).add
      ((h.bounded.bounded _).mul_abs.add hz.mul_abs)
  obtain ⟨hf,hg⟩ := hb.axis_bounds C hr i
  exact ⟨(hf.mul_left _).trans he,(hg.mul_left _).trans he⟩

lemma side (C : Lens V) (hr : AxisChoice.Ready F X) (hz : d*S.z ≲ₐ S.y) :
    d*(S.x*S.eval (grad (C.f i) eX)) ≲ₐ S.y := by
  have he := ((hb.axial_bound C hr i).mul_left d).trans h.axial
  apply add_diff _ he
  rw [← mul_sub]
  apply ((hb.axis_gradient (C.f_an i)).mul_left d).trans
  rw [mul_left_comm,mul_add]
  exact (hb.small.weak.bounded _).trans ((h.bounded.bounded S.y).mul_abs.add hz.mul_abs)

end Units
end Spot
end FastSector

end STLC3
