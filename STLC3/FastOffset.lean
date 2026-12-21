/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {m k : ℕ} {X : System m} {j : Label m} {F : Frame}
  {L : Axis} {Q : ℝ → State} {V : Field} {t : ℝ → ℝ}
  {u : State} {x y : Plane} {s : ℝ}

lemma at_scale {g : ℝ → ℝ} {b : ℝ} (h : Leading k g b)
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ g s) : 0 ≤ b := by
  apply ge_of_tendsto h.scaled
  filter_upwards [hl,self_mem_nhdsWithin] with s hs hp
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hp) _)) hs

lemma section_upper {C : ℝ} (h : Leading k Q u)
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), F.Z (Q s) ≤ C * ‖F.P (Q s)‖) :
    F.Z u ≤ C * ‖F.P u‖ := by
  apply le_of_tendsto_of_tendsto (h.clm (A := fun _ => F.Z) analyticAt_const).scaled
    ((h.clm (A := fun _ => F.P) analyticAt_const).scaled_norm.const_mul C)
  filter_upwards [hl,self_mem_nhdsWithin] with s hs hp
  rw [smul_eq_mul,← div_eq_inv_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (pow_nonneg (le_of_lt hp) _)

lemma section_lower {C : ℝ} (h : Leading k Q u)
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), -F.Z (Q s) ≤ C * ‖F.P (Q s)‖) :
    -F.Z u ≤ C * ‖F.P u‖ := by
  simpa using section_upper (F := F) (C := C) h.neg (by simpa using hl)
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

lemma drift_normal (h : f.Realizes P Q b c) (V : Field) (t : ℝ → ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      w.normal s (drift w.raised V t s) = radial t s * w.drop V s := by
  filter_upwards [w.normal_tangent h] with s hs
  rw [drift,map_sub,hs,map_smul,smul_eq_mul,drop,mul_neg,zero_sub]

lemma normal_one (h : f.Realizes P Q b c) (u : State) :
    |F.Z u - w.normal 0 u| ≤ b*‖F.P u‖ := by
  rw [w.normal_zero,Frame.normal,sub_apply,ContinuousLinearMap.comp_apply,
    sub_sub_cancel,← Real.norm_eq_abs]
  exact ((f.L 0).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (normal_initial h) (norm_nonneg _))

variable {w}
lemma Negative.offset_order (hn : w.Negative (X.vertex j))
    (A : RadialArc w.plane) (h : f.Realizes P Q b c)
    (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0) :
    ∃ k u, 0 < k ∧ u ≠ 0 ∧ Leading k (offset w.raised X j t) u := by
  have hall : ¬ ∀ᶠ s in 𝓝 (0:ℝ), offset w.raised X j t s = 0 := by
    intro he
    have he' := he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨_,_,hd⟩ := hn.raised h (X.velocity_analytic (corner j))
    suffices ∀ᶠ _ in 𝓝[>] (0:ℝ), False from this.exists.choose_spec
    filter_upwards [he',radial_null he',
      (radial_offset X j w.raised_analytic ha ht).filter_mono nhdsWithin_le_nhds,
      w.drift_normal h (X.vertex j) t,hd,w.projected,w.radial_ne A] with s hs hr h₁ h₂ h₃ h₄ h₅
    have ha' : w.raised s = Turn.axis X j t s := sub_eq_zero.mp hs
    rw [← ha'] at h₁
    have hv : drift w.raised (X.vertex j) t s = 0 := h₁.symm.trans hr
    rw [hv,map_zero] at h₂
    have hx := (mul_eq_zero.mp h₂.symm).resolve_right h₃.2.2.ne'
    rw [drift,hx,zero_smul,sub_zero] at hv
    exact h₅ (by rw [h₄.2,hv,map_zero])
  obtain ⟨k,u,hu,hk⟩ := Leading.exists_of_nonzero
    (offset_analytic X j w.raised_analytic ha ht) hall
  exact ⟨k,u,hk.positive_degree hu (offset_zero X j w.raised_zero ht),hu,hk⟩

end Visit
end Hierarchy.Family
end STLC3
