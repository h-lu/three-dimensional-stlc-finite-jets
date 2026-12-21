/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DualPhase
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

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i true M T)
include L


lemma radial_class : D.HClass V i :=
  Spot.Radial.leg fun _ hu => (L.charged _ hu).horizontal L.member

lemma direct_x : Direct C.ε (fun u => (D.spot u).x) := L.horizontal_direct L.radial_class

lemma fix_y (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (D.spot u).y ∼ₐ (D.spot v).y := (L.level L.radial_class hu hv).1

lemma radial_time (hu : u ∈ Ioo (0:ℝ) 1) : D.time ≲ₐ (D.spot u).x :=
  L.time_bound L.radial_class.1 fun _ hv => L.radial.full
    (fun _ hz => ((L.horizontal_speed L.radial_class).2 _ hz).mul_left D.time)
    (fun _ hz => (L.basic _ hz).xp) hu hv

lemma radial_price (hu : u ∈ Icc (0:ℝ) 1) : T*(D.spot u).x ≲ₐ (D.spot u).y :=
  ((L.point _ hu).low_fast L.radial_class.1 (L.radial_class.2 _ hu)).1.swap

lemma q_travel (hg : ∀ w ∈ Ioo (0:ℝ) 1, P.G (D.spot w) ≲ₐ R)
    (ha : ∀ w ∈ Ioo (0:ℝ) 1, P.G (D.spot w) ≪ₐ R ∨ P.A i = 0)
    (ht : ∀ w ∈ Ioo (0:ℝ) 1, (D.spot w).y*(T*(D.spot w).x) ≪ₐ R)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hq : (D.spot v).Q C ≲ₐ R) :
    (D.spot u).Q C - (D.spot v).Q C ≪ₐ R := by
  rw [Spot.Q,Spot.Q,← mul_sub]
  refine Faint.unit_mul (scalar_size _ _) (L.second_rate.inner_keep ?_ hu hv
    (((D.spot v).q_size C).2.trans hq))
  intro w hw
  have hw' := Ioo_subset_Icc_self hw
  have he := (L.point _ hw').level_rate L.radial_class.1 (L.radial_class.2 _ hw')
  have hc := L.charged _ hw'
  apply ((L.radial_time hw).mul_right _).faint
  apply hc.radial_rate he.1
  · exact ((D.spot w).q_size C).1.trans (left_abs _ _)
  · exact (hg _ hw).trans (right_abs _ _)
  · exact (ha _ hw).imp_left fun h => h.trans (right_abs _ _)
  exact (ht _ hw).trans (right_abs _ _)

end Phase
end Leg
end FastSector

end STLC3
