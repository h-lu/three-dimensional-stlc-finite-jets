/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitChoose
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

variable {f}
namespace Visit
variable (w : f.Visit)

variable {V W : Field} {j l : Fin n}

/-- Negative on the true arc, at the scale of the common base price. -/
def Negative (V : Field) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), d * w.price s ≤ -w.p s (V (w.q s))

def normal (s : ℝ) : Axis := (w.pz s)⁻¹ • w.p s
def drop (V : Field) (s : ℝ) := -w.normal s (V (w.raised s))

lemma normal_analytic : AnalyticAt ℝ w.normal 0 :=
  (w.pz_analytic.inv (by rw [w.pz_zero]; exact one_ne_zero)).fun_smul w.p_analytic

lemma normal_zero : w.normal 0 = F.normal (f.L 0) := by
  simp [normal,w.pz_zero,w.p_zero,covector]

lemma normal_unit : ∀ᶠ s in 𝓝[>] (0:ℝ), w.normal s (F.point 0 1) = 1 := by
  filter_upwards [w.pz_limit.eventually_const_lt one_pos] with s hs
  exact inv_mul_cancel₀ hs.ne'

lemma normal_tangent (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.normal s (radial w.raised s) = 0 := by
  filter_upwards [w.tangent h] with s hs
  rw [normal,smul_apply,hs,smul_zero]

lemma normal_close (h : f.Realizes P Q b c) (hb : 0 < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖w.normal s - F.Z‖ ≤ (‖F.P‖+1)*b := by
  have hp : ‖f.L 0‖ ≤ b := le_of_tendsto
    (f.L_analytic.continuousAt.tendsto.norm.mono_left nhdsWithin_le_nhds)
    (h.small.mono fun _ hs => hs.2.2.2)
  have hn := (w.normal_analytic.continuousAt.tendsto.sub
    (tendsto_const_nhds (x := F.Z))).norm
  apply (hn.mono_left nhdsWithin_le_nhds).eventually_le_const
  rw [w.normal_zero,Frame.normal,sub_right_comm,sub_self,zero_sub,norm_neg]
  apply ((f.L 0).opNorm_comp_le _).trans_lt
  have hb' : 0 < (b:ℝ) := hb
  linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg F.P)]

lemma drop_analytic (hv : AnalyticAt ℝ V 0) : AnalyticAt ℝ (w.drop V) 0 :=
  (analytic_eval w.normal_analytic (hv.comp_of_eq w.raised_analytic w.raised_zero)).fun_neg

lemma slot_negative (h : f.Realizes P Q b c) (hj : w.AtSlot j) (hl : f.Live j) :
    w.Negative (X.vertex (i j)) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [w.slot_price hj hl,w.price_pos h,w.right.eventually f.price_times,
    w.right.eventually f.coeffs_factors] with s he hp ht hc
  rw [he,neg_neg,one_mul,← ht]
  exact le_mul_of_one_le_right hp.le (hc.2 j)

theorem switch_negative (h : f.Realizes P Q b c) (hjl : j < l) (hj : f.Live j) (hl : f.Live l)
    (hz : ∀ k, j < k → k < l → ¬ f.Live k) :
    (after f j).Negative (X.vertex (i j)) ∧ (after f j).Negative (X.vertex (i l)) :=
  ⟨(after f j).slot_negative h after_slot hj,(after f j).slot_negative h (after_next hjl hz) hl⟩

lemma field_error (h : f.Realizes P Q b c) (ha : AnalyticAt ℝ V 0) :
    Tendsto (fun s => ‖V (w.raised s)-V (w.q s)‖ / w.price s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L,U,hU,hL⟩ := ha.contDiffAt.exists_lipschitzOnWith
  have ht := (w.liftDist_small h).const_mul (L:ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [w.price_pos h] with s hs
    exact div_nonneg (norm_nonneg _) hs.le
  filter_upwards [w.q_limit.eventually_mem hU,w.raised_limit.eventually_mem hU,
    w.price_pos h] with s hs ht' hp
  have he := hL.dist_le_mul _ ht' _ hs
  rw [dist_eq_norm,dist_eq_norm,norm_sub_rev (w.raised s)] at he
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hp.le

lemma pairing_error (h : f.Realizes P Q b c) (ha : AnalyticAt ℝ V 0) :
    Tendsto (fun s => |w.p s (V (w.raised s)) - w.p s (V (w.q s))| / w.price s)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (w.p_analytic.continuousAt.tendsto.norm.mono_left nhdsWithin_le_nhds).mul
    (w.field_error h ha)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [w.price_pos h] with s hs
    exact div_nonneg (abs_nonneg _) hs.le
  filter_upwards [w.price_pos h] with s hp
  rw [← map_sub,← Real.norm_eq_abs,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((w.p s).le_opNorm _) hp.le

variable {w}
lemma Negative.raised (hn : w.Negative V) (h : f.Realizes P Q b c) (ha : AnalyticAt ℝ V 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      d*w.price s ≤ -w.p s (V (w.q s)) ∧
      -w.p s (V (w.q s)) / 4 ≤ w.drop V s ∧ 0 < w.drop V s := by
  obtain ⟨d,hd,hh⟩ := hn
  refine ⟨d,hd,?_⟩
  filter_upwards [hh,w.price_pos h,(w.pairing_error h ha).eventually_le_const (half_pos hd),
    w.pz_limit.eventually_const_lt one_pos,w.pz_limit.eventually_le_const
      (show (1:ℝ)<2 by norm_num)] with s hs hp he hz hu
  have he' := (abs_le.mp ((div_le_iff₀ hp).mp he)).2
  have h₀ := mul_pos hd hp
  have hq : 0 < -w.p s (V (w.q s)) / 4 := by linarith
  refine ⟨hs,?_,?_⟩
  · rw [drop,normal,smul_apply,smul_eq_mul,← div_eq_inv_mul,
      ← neg_div,le_div_iff₀ hz]
    linarith only [h₀,hs,he',mul_le_mul_of_nonneg_left hu hq.le]
  rw [drop,normal,smul_apply,smul_eq_mul,← div_eq_inv_mul,← neg_div]
  exact div_pos (by linarith) hz

end Visit
end Hierarchy.Family
end STLC3
