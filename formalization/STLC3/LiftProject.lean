/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectionRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {F : Frame} {n : Axis} {L : Projector} {H : EndPlane}
    {x y : Plane} {u v : State} {s b : ℝ}

/-- The projected determinant with the radial tangent first. -/
def projected (π : State → Plane) (q : ℝ → State) (V : Field) (s : ℝ) : ℝ :=
  det (radial (π ∘ q) s) (fderiv ℝ π (q s) (V (q s)))

lemma chain {q : ℝ → State} {π : State → Plane} (hπ : AnalyticAt ℝ π 0)
    (hq : AnalyticAt ℝ q 0) (hz : q 0 = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), radial (π ∘ q) s = fderiv ℝ π (q s) (radial q s) := by
  have ht := hq.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually hπ.eventually_analyticAt,hq.eventually_analyticAt] with s hs hu
  rw [radial,(hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    hu.differentiableAt.hasDerivAt).deriv,radial,map_smul]

lemma overhead_nonneg (F : Frame) (n : Axis) (L : Projector) :
    0 ≤ overhead F n L := mul_nonneg (norm_nonneg _) (norm_nonneg _)

end Turn

namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

open ArcFlow
variable {a : ℝ → ℝ} {v : Input m} {V : Field} {e : ℕ} {u : State}

open Turn
variable {j : Label m} {C : ℝ}

variable {t : ℝ → ℝ} {H : Stage F X X.opposite α M N n n}

variable {π : State → Plane} {J : ℝ → Projector}

lemma jac_limits (h : f.Realizes P Q b c) (hb : 0 < b) {L : Projector}
    (hr : Rate F L b) (hJ : Tendsto J (𝓝[>] 0) (𝓝 L)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      |jac (Turn.restrict F (w.normal s) (J s)) - area F L| ≤ |area F L| / 4 ∧
      overhead F (w.normal s) (J s) * (5*b) ≤ |area F L| / 4 := by
  filter_upwards [w.normal_close h hb,hJ.eventually (ball_mem_nhds L
    (show 0 < (b:ℝ) from hb))] with s hs ht
  rw [dist_eq_norm] at ht
  exact hr.2 _ hs _ ht.le

variable {w}
lemma Negative.lift_cost (hn : w.Negative V) (h : f.Realizes P Q b c)
    (hv : AnalyticAt ℝ V 0) (ht : w.Transverse V C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), cost F (w.normal s) (radial w.raised s) (V (w.raised s)) <
      C * |w.liftCross V s| := by
  obtain ⟨_,_,hh⟩ := hn.raised h hv
  filter_upwards [ht,w.projected,w.normal_tangent h,hh] with s hs hp hu hm
  rw [Turn.cost,hu,abs_zero,zero_mul,add_zero,← hp.2,abs_of_neg (neg_pos.mp hm.2.2)]
  exact hs

theorem Negative.project_lift (hn : w.Negative V) (A : RadialArc w.plane)
    (h : f.Realizes P Q b c) (hb : 0 < b) (hv : AnalyticAt ℝ V 0)
    (ht : w.Transverse V (5*b)) (hπ : AnalyticAt ℝ π 0) (hr : Rate F (fderiv ℝ π 0) b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Orients (area F (fderiv ℝ π 0)) (w.liftCross V s)
      (Turn.projected π w.raised V s) := by
  have hc := hn.actual A h hv (by positivity) ht
  have hJ := hπ.fderiv.continuousAt.tendsto.comp w.raised_limit
  filter_upwards [hc.nonzero,hn.lift_cost h hv ht,w.normal_unit,w.projected,
    (chain hπ w.raised_analytic w.raised_zero).filter_mono nhdsWithin_le_nhds,
    w.jac_limits h hb hr hJ] with s hs hm hu hp he hj
  rw [Turn.projected,he,liftCross,hp.2]
  refine project_bound hu hr.1 ?_ ?_ hj.1
  · rw [← hp.2]; exact hs.2
  rw [← hp.2]
  refine (mul_le_mul_of_nonneg_left hm.le (overhead_nonneg _ _ _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj.2 (abs_nonneg _)

end Visit
end Hierarchy.Family
end STLC3
