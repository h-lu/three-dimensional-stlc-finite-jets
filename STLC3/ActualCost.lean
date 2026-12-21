/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiftProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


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

lemma true_normal (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.normal s (radial w.q s) = -radial w.height s := by
  filter_upwards [w.raised_radial.filter_mono nhdsWithin_le_nhds,w.normal_tangent h,
    w.normal_unit] with s he hs ht
  rw [he,map_add,map_smul,ht,smul_eq_mul,mul_one] at hs
  exact eq_neg_of_add_eq_zero_left hs

lemma true_leading (A : RadialArc w.plane) (h : f.Realizes G.left G.right b c)
    (hb : 0 < b) (ha : α ≤ 2*b) : ∃ u, Leading A.k w.q u := by
  have hl : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖w.q s‖ ≤
      (F.invNorm * (1+2*b)) * ‖w.plane s‖ := by
    filter_upwards [w.small h hb ha] with s hs
    have hh := F.coord_bound (w.q s) 0
    simp only [map_zero,sub_zero] at hh
    rw [plane,mul_assoc,add_mul,one_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hs.1 _) F.invNorm_nonneg)
  obtain ⟨u,hu,_⟩ := A.leading.dominated w.q_analytic hl
  exact ⟨u,hu⟩

lemma vanishing_overhead (A : RadialArc w.plane) (h : f.Realizes G.left G.right b c)
    (hb : 0 < b) (ha : α ≤ 2*b) (hπ : AnalyticAt ℝ π 0)
    (hz : fderiv ℝ π 0 (F.point 0 1) = 0) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ),
      overhead F (w.normal s) (fderiv ℝ π (w.q s)) ≤ C * ‖w.plane s‖ := by
  obtain ⟨u,hu⟩ := w.true_leading A h hb ha
  let g := fun q => fderiv ℝ π q (F.point 0 1)
  have hg : AnalyticAt ℝ g 0 := analytic_eval hπ.fderiv analyticAt_const
  have hv : Leading A.k (fun s => w.q s - (0:State)) u := by simpa
  have hl := hv.difference (b := fun _ => 0) hg w.q_analytic analyticAt_const w.q_zero rfl
  rw [show g 0 = 0 from hz] at hl
  simp only [sub_zero] at hl
  let C := ‖fderiv ℝ g 0 u‖ / ‖A.v‖ + 1
  have hc : ‖fderiv ℝ g 0 u‖ < C * ‖A.v‖ := by
    have hp := norm_pos_iff.mpr A.ne
    rw [show C = _ from rfl,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    exact lt_add_of_pos_right _ hp
  let D := ‖Turn.restrict F (w.normal 0) (fderiv ℝ π 0)‖ + 1
  have hd := (restrict_cont F).norm.continuousAt.tendsto.comp
    ((w.normal_analytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (hπ.fderiv.continuousAt.tendsto.comp w.q_limit))
  refine ⟨D*C,?_⟩
  filter_upwards [hl.norm_lt A.leading hc,hd.eventually_le_const
    (show ‖Turn.restrict F (w.normal 0) (fderiv ℝ π 0)‖ < D from lt_add_one _)] with s he hh
  rw [overhead,mul_assoc]
  exact mul_le_mul hh he.le (norm_nonneg _) (show 0 ≤ D by unfold D; positivity)

variable {w}
lemma Negative.true_cost (hn : w.Negative V) (h : f.Realizes P Q b c)
    (hv : AnalyticAt ℝ V 0) :
    ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Turn.cost F (w.normal s) (radial w.q s) (V (w.q s)) ≤
        g s * |w.p s (V (w.q s))| := by
  obtain ⟨d,hd,hh⟩ := hn
  let g := fun s => ‖radial w.plane s‖ * |(w.pz s)⁻¹| +
    |radial w.height s / w.price s| / d * ‖F.P (V (w.q s))‖
  refine ⟨g,?_,?_⟩
  · have h₁ := ((radial_analytic w.plane_analytic).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).norm.mul (w.pz_limit.inv₀ one_ne_zero).abs
    have h₂ := ((w.radial_small h).abs.div_const d).mul
      (((F.P.analyticAt _).comp (hv.comp_of_eq w.q_analytic w.q_zero)).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds).norm
    simpa only [radial_zero,norm_zero,abs_zero,zero_div,zero_mul,zero_add] using! h₁.add h₂
  filter_upwards [w.true_normal h,hh,w.projected,w.price_pos h] with s hs hu hp ht
  have hl := hu.trans (neg_le_abs _)
  have he : |radial w.height s| ≤ |radial w.height s / w.price s| / d *
      |w.p s (V (w.q s))| := by
    rw [abs_div,abs_of_pos ht]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg (radial w.height s))]
  rw [Turn.cost,hs,abs_neg,← hp.1,normal,smul_apply,smul_eq_mul,abs_mul]
  unfold g
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (F.P (V (w.q s))))]

end Visit
end Hierarchy.Family
end STLC3
