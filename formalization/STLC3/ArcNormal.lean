/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcContact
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

lemma price_analytic : AnalyticAt ℝ w.price 0 := f.price_analytic.comp_of_eq w.analytic w.zero

lemma price_zero : w.price 0 = 0 := by rw [price,w.zero,f.price_zero]

lemma normal_initial (h : f.Realizes P Q b c) :
    ‖f.L 0‖ ≤ b := le_of_tendsto
      (f.L_analytic.continuousAt.tendsto.norm.mono_left nhdsWithin_le_nhds)
      (h.small.mono fun _ hs => hs.2.2.2)

lemma residual_eq (h : f.Realizes P Q b c) (V : Field) (a : ℝ → ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), -w.normal s (residual w.raised V a s) = w.drop V s := by
  filter_upwards [w.normal_tangent h] with s hs
  rw [ArcFlow.residual,map_sub,map_smul,hs,smul_zero,sub_zero,drop]

variable {w}
lemma Negative.price_lead (hn : w.Negative V) (h : f.Realizes P Q b c)
    (hv : AnalyticAt ℝ V 0) (he : Leading e (residual w.raised V a) u) :
    ∃ b, Leading e w.price b := by
  obtain ⟨d,hd,hh⟩ := hn.raised h hv
  have hx := (he.clm w.normal_analytic).neg
  have hl : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖w.price s‖ ≤
      (4/d) * ‖-w.normal s (residual w.raised V a s)‖ := by
    filter_upwards [w.price_pos h,w.residual_eq h V a,hh] with s hs hr ht
    rw [hr,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg ht.2.2.le,div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [ht.1,ht.2.1]
  obtain ⟨b,hb,_⟩ := hx.dominated w.price_analytic hl
  exact ⟨b,hb⟩

lemma Negative.residual_lead (hn : w.Negative V) (h : f.Realizes P Q b c)
    (hv : AnalyticAt ℝ V 0) (ha : AnalyticAt ℝ a 0) :
    ∃ e u, u ≠ 0 ∧ Leading e (residual w.raised V a) u ∧ 0 ≤ -w.normal 0 u := by
  obtain ⟨_,_,hh⟩ := hn.raised h hv
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < -w.normal s (residual w.raised V a s) := by
    filter_upwards [hh,w.residual_eq h V a] with s hs he
    rw [he]; exact hs.2.2
  obtain ⟨e,u,hu,he⟩ := Leading.exists_of_nonzero
    (residual_analytic w.raised_analytic w.raised_zero hv ha) (by
      intro hz
      obtain ⟨s,hs,he⟩ := (hp.and (hz.filter_mono nhdsWithin_le_nhds)).exists
      simp [he] at hs)
  refine ⟨e,u,hu,he,ge_of_tendsto (he.clm w.normal_analytic).neg.scaled ?_⟩
  filter_upwards [hp,self_mem_nhdsWithin] with s hs ht
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt ht) _)) hs.le

lemma normal_estimate (h : f.Realizes P Q b c) (hu : u ≠ 0) (hn : 0 ≤ -w.normal 0 u)
    (he : F.gain α u 0 ≤ 0) :
    F.P u ≠ 0 ∧ -w.normal 0 u ≤ (α+b)*‖F.P u‖ := by
  rw [w.normal_zero,Frame.normal,sub_apply,ContinuousLinearMap.comp_apply] at hn ⊢
  simp only [Frame.gain,map_zero,zero_sub,sub_zero] at he
  have hl := (f.L 0).le_opNorm (F.P u)
  rw [Real.norm_eq_abs] at hl
  constructor
  · intro hp
    rw [hp,map_zero,sub_zero] at hn
    rw [hp,norm_zero,mul_zero,sub_zero] at he
    have hz : F.Z u = 0 := by linarith
    have hh := F.point_coord u
    rw [hp,hz] at hh
    exact hu (hh.symm.trans (map_zero F.symm))
  linarith only [he,hl,le_abs_self (f.L 0 (F.P u)),
    mul_le_mul_of_nonneg_right (normal_initial h) (norm_nonneg (F.P u))]

/-- Any analytic tangential correction is allowed, with no upper bound
on the order of contact of the field with the lifted arc. -/
theorem Negative.residual_lower (hn : w.Negative (X.velocity v))
    (h : f.Realizes P Q b c) (hb : 0 < b)
    (hg : Protected F α w.raised w.price M) {hv : InCube v}
    (hm : Allows M w.raised X hv) (ha : AnalyticAt ℝ a 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.drop (X.velocity v) s <
      (α + 2*b) * ‖F.P (residual w.raised (X.velocity v) a s)‖ := by
  obtain ⟨e,u,hu,he,h₀⟩ := hn.residual_lead h (X.velocity_analytic _) ha
  obtain ⟨_,hp⟩ := hn.price_lead h (X.velocity_analytic _) he
  have hh := hg.contact w.raised_analytic w.raised_zero hm ha he hp
  obtain ⟨hp',hle⟩ := normal_estimate h hu h₀ hh
  have hl : ‖-w.normal 0 u‖ < (α + 2*b) * ‖F.P u‖ := by
    rw [Real.norm_of_nonneg h₀]
    exact hle.trans_lt (mul_lt_mul_of_pos_right (by linarith [show 0 < (b:ℝ) from hb])
      (norm_pos_iff.mpr hp'))
  have hl' := (he.clm w.normal_analytic).neg.norm_lt
    (he.clm (A := fun _ => F.P) analyticAt_const) hl
  filter_upwards [hl',w.residual_eq h (X.velocity v) a] with s hs ht
  rw [ht,Real.norm_eq_abs] at hs
  exact (le_abs_self _).trans_lt hs

end Visit
end Hierarchy.Family
end STLC3
