/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}


def Ground.Visible (S : Ground F) (V : Field) :=
  ∀ f : ℝ → ℝ, AnalyticAt ℝ f 0 → ∃ k e, Leading k (ArcFlow.residual S.Q V f) e ∧ F.P e ≠ 0

lemma apart_of_eq (h₁ : Leading n Q q) (h₂ : Leading l R r)
    (hq : F.P q ≠ 0) (hr : F.P r ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), ‖F.P (Q s)‖*‖F.P (R s)‖ = |area F (Q s) (R s)|) :
    Apart F q r := by
  have hh := (h₁.clm (A := fun _ => F.P) analyticAt_const).scaled_norm.mul
    (h₂.clm (A := fun _ => F.P) analyticAt_const).scaled_norm
  have hi := (area_lead F h₁ h₂).scaled_norm
  have ho : ‖F.P q‖*‖F.P r‖ = ‖area F q r‖ := by
    apply tendsto_nhds_unique_of_eventuallyEq hh hi
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
    rw [div_mul_div_comm,hs,pow_add,Real.norm_eq_abs]
  exact norm_ne_zero_iff.mp (ho.symm.trans_ne (mul_ne_zero (norm_ne_zero_iff.mpr hq)
    (norm_ne_zero_iff.mpr hr)))

lemma Ground.leg (hv : InCube u) (hz : X.velocity u 0 = 0)
    (hn : S.Negative (X.velocity u)) (h : S.Visible (X.velocity u)) :
    Nonempty (Leg S X u) := by
  obtain ⟨k,e,hk,he⟩ := h (fun _ => 0) analyticAt_const
  have hb : Leading k (fun s => X.velocity u (S.Q s)) e := by
    exact hk.congr (Eventually.of_forall fun s => by simp [ArcFlow.residual])
  have h₁ : Leading S.n (fun s => S.Q s-(0:State)) S.q := by simpa using S.leading
  have h₂ := h₁.difference (b := fun _ => 0) (X.velocity_analytic u) S.arc
    analyticAt_const S.zero rfl
  simp only [hz,sub_zero] at h₂
  obtain ⟨a,ha,hh⟩ := orthogonal (S.radial_lead.clm (A := fun _ => F.P) analyticAt_const)
    S.proj (h₂.clm (A := fun _ => F.P) analyticAt_const)
  obtain ⟨l,r,hl,hr⟩ := h a ha
  refine ⟨⟨hv,hz,hn,k,e,hb,he,l,a,r,ha,hl,apart_of_eq S.radial_lead hl S.proj hr ?_⟩⟩
  filter_upwards [hh] with s hs
  simp only [ArcFlow.residual,MonotoneChart.area,map_sub,map_smul,det_sub,det_mul,
    det_self,mul_zero,sub_zero]
  exact hs.2

end Coupled
end STLC3
