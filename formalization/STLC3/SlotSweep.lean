/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
lemma det_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Plane} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun s => det (f s) (g s)) x := by
  have hc {a : E → Plane} (h : AnalyticAt ℝ a x) (j : Fin 2) :
      AnalyticAt ℝ (fun t => a t j) x :=
    ((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).analyticAt _).comp h
  exact ((hc hf 0).fun_mul (hc hg 1)).fun_sub ((hc hf 1).fun_mul (hc hg 0))

lemma shear (x y : Plane) (s t : ℝ) : det (s • x + t • y) y = s * det x y := by
  rw [det_swap,det_add,det_mul,det_mul,det_self,mul_zero,add_zero]
  rw [det_swap x y,mul_neg,neg_neg]
end Turn

namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)


def sweep (J : State → Projector) (z : ℝ × ℝ) :=
  det (J (f.strip j z) (fderiv ℝ (f.strip j) z (1,0)))
      (J (f.strip j z) (X.vertex (i j) (f.strip j z)))

lemma sweep_analytic (hJ : AnalyticAt ℝ J 0) : AnalyticAt ℝ (f.sweep j J) 0 := by
  have hf := f.strip_analytic j
  have h := hJ.comp_of_eq hf (f.strip_zero j)
  exact det_family (analytic_eval h (analytic_eval hf.fderiv analyticAt_const))
    (analytic_eval h ((X.velocity_analytic (corner (i j))).comp_of_eq hf (f.strip_zero j)))

lemma strip_second : ∀ᶠ z in 𝓝 (0:ℝ × ℝ),
    fderiv ℝ (f.strip j) z (0,1) = X.vertex (i j) (f.strip j z) := by
  filter_upwards [(f.strip_analytic j).eventually_analyticAt,f.strip_velocity j] with z ha hd
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t => (z.1,t))
    z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _))).unique hd

variable {f j}
namespace Pick
variable (a : f.Pick j)

lemma radial_visit :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial a.visit.q s =
      (radial a.path s).1 • fderiv ℝ (f.strip j) (a.path s) (1,0) +
      (radial a.path s).2 • X.vertex (i j) (a.visit.q s) := by
  filter_upwards [a.limit.eventually (f.strip_analytic j).eventually_analyticAt,
    a.limit.eventually (f.strip_second j),
    a.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs he ht
  have hh := hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s ht.differentiableAt.hasDerivAt
  have hd : radial a.visit.q s = fderiv ℝ (f.strip j) (a.path s) (radial a.path s) := by
    rw [a.eq,radial,hh.deriv,radial,map_smul]
  rw [hd]
  conv =>
    lhs
    arg 2
    rw [show radial a.path s = (radial a.path s).1 • ((1:ℝ),(0:ℝ)) +
        (radial a.path s).2 • ((0:ℝ),(1:ℝ)) by ext <;> simp]
  rw [map_add,map_smul,map_smul,he]
  rfl

/-- Moving the selected time within the slot introduces only a multiple
of the second column. -/
lemma sweep_eq (J : State → Projector) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), det (J (a.visit.q s) (radial a.visit.q s))
      (J (a.visit.q s) (X.vertex (i j) (a.visit.q s))) =
      (radial a.path s).1 * f.sweep j J (a.path s) := by
  filter_upwards [a.radial_visit] with s hs
  rw [hs,map_add,map_smul,map_smul,shear]
  rfl

lemma cross_eq :
    ∀ᶠ s in 𝓝[>] (0:ℝ), a.visit.cross (X.vertex (i j)) s =
      (radial a.path s).1 * f.sweep j (fun _ => F.P) (a.path s) := by
  filter_upwards [a.sweep_eq (fun _ => F.P),a.visit.projected] with s hs ht
  rw [Visit.cross,ht.1]
  exact hs

lemma project_eq (hπ : AnalyticAt ℝ π 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Turn.projected π a.visit.q (X.vertex (i j)) s =
      (radial a.path s).1 * f.sweep j (fderiv ℝ π) (a.path s) := by
  filter_upwards [a.sweep_eq (fderiv ℝ π),
    (chain hπ a.visit.q_analytic a.visit.q_zero).filter_mono nhdsWithin_le_nhds] with s hs ht
  rw [Turn.projected,ht]
  exact hs

end Pick
end Hierarchy.Family
end STLC3
