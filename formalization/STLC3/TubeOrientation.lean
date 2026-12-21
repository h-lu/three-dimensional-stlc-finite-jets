/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeMatch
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

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

/-- The leading transverse coefficient controls the determinant
against any last column close to the vertical unit vector. -/
lemma Leg.oriented (B : Leg S X u) :
    ∀ᶠ p in 𝓝 ((0:ℝ),F.point 0 1), 0 < p.1 →
      0 < vol F (radial S.Q p.1) (X.velocity u (S.Q p.1)) p.2 *
          area F S.axis B.r := by
  obtain ⟨A,hA,h₁,h₂⟩ := S.radial_lead
  obtain ⟨R,hR,h₃,h₄⟩ := B.lead
  have hh : AnalyticAt ℝ (fun p : Tube.Start => vol F (A p.1) (R p.1) p.2 * area F S.axis B.r)
      (0,F.point 0 1) :=
    (vol_an _ (hA.comp_of_eq (analytic_fst _) rfl)
      (hR.comp_of_eq (analytic_fst _) rfl) (analytic_snd _)).fun_mul analyticAt_const
  have hp : 0 < vol F (A 0) (R 0) (F.point 0 1) * area F S.axis B.r := by
    rw [h₁,h₃,vol_last]
    exact mul_self_pos.mpr B.across
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hp),
    continuousAt_fst.eventually h₂,continuousAt_fst.eventually h₄] with p h ha hr hs
  change 0 < vol F (A p.1) (R p.1) p.2 * area F S.axis B.r at h
  unfold ArcFlow.residual at hr
  rw [← vol_shear F _ _ _ (B.a p.1),hr,ha,vol_scale,vol_second,mul_assoc,mul_assoc]
  exact mul_pos (pow_pos hs _) (mul_pos (pow_pos hs _) h)

lemma Ordered.reversed (ho : Ordered B D) :
    ∀ᶠ p in 𝓝 ((0:ℝ),F.point 0 1), 0 < p.1 →
      vol F (radial S.Q p.1) (X.velocity u (S.Q p.1)) p.2 *
        vol F (radial S.Q p.1) (X.velocity v (S.Q p.1)) p.2 < 0 := by
  filter_upwards [B.oriented,D.oriented] with p h₁ h₂ hp
  have h := mul_pos (h₁ hp) (h₂ hp)
  rw [mul_mul_mul_comm] at h
  exact lt_of_not_ge fun hn => (mul_nonpos_of_nonneg_of_nonpos hn ho.opposite.le).not_gt h

lemma sign_of_vol (h : vol F x y z * vol F x r z < 0)
    (he : r = a • x - b • y - c • z) : 0 < b := by
  have hc : vol F x z z = 0 := by rw [vol_cycle,vol_repeat]
  rw [he,vol_swap F x (_ - _),sub_eq_add_neg,← neg_smul,vol_add,vol_scale,
    vol_cycle F z x z,hc,sub_eq_add_neg,← neg_smul,vol_add,vol_scale,vol_scale,
    vol_repeat,vol_swap F y x z] at h
  have hh : 0 < (vol F x y z)^2 * b := by nlinarith only [h]
  exact pos_of_mul_pos_right hh (sq_nonneg _)

end Coupled
end STLC3
