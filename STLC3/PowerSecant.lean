/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThresholdFixed
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame
namespace RayHeight
variable {k : ℚ} {d q : ℝ}

lemma power_func (k : ℚ) : Func (fun x : ℝ => x^(k:ℝ)) := by
  have h := rational_func k
  have ha := (h.comp Func.id.neg).mul (Func.const (Real.cos ((k:ℝ)*Real.pi)))
  have hv := Func.ite (Func.id.lt (Func.const 0)) ha
    (Func.ite (Func.id.eq (Func.const 0)) (Func.const ((0:ℝ)^(k:ℝ))) h)
  convert hv using 1
  ext x
  by_cases hx : x < 0
  · simp [hx,neg_pos.mpr hx,Real.rpow_def_of_neg hx,
      Real.rpow_def_of_pos (neg_pos.mpr hx),Real.log_neg_eq_log]
  rcases (not_lt.mp hx).eq_or_lt with rfl|hp
  · simp
  simp [hp,hp.ne',hx]

def psi (k : ℚ) (d : ℝ) :=
  if d = 0 then (k:ℝ) else (1-(1-d)^(k:ℝ))/d

lemma psi_func (k : ℚ) : Func (psi k) :=
  Func.ite (Func.id.eq (Func.const 0)) (Func.const (k:ℝ))
    (((Func.const 1).sub ((power_func k).comp ((Func.const 1).sub Func.id))).div Func.id)

lemma psi_lower (hk : 1 ≤ k) (hd : d ∈ Icc (0:ℝ) 1) : 1 ≤ psi k d := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [psi]
  split_ifs with he
  · exact hk'
  rw [le_div_iff₀ (hd.1.lt_of_ne (Ne.symm he))]
  linarith only [Real.rpow_le_self_of_le_one (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1) hk']

lemma psi_bound (hk : 1 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∀ d ∈ Ioc (0:ℝ) 1, |psi k d| ≤ K := by
  obtain ⟨_,K,_,hK,he⟩ := power_secants (zero_lt_one.trans_le hk)
  refine ⟨K,hK,?_⟩
  intro d hd
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2⟩
  rw [abs_of_pos (zero_lt_one.trans_le (psi_lower hk hd')),psi,ite_eq_right hd.1.ne',
    div_le_iff₀ hd.1]
  simpa using (he 1 one_pos d hd').2

lemma psi_coeff (k : ℚ) (hd : d ∈ Ioc (0:ℝ) 1) (hq : 0 ≤ q) :
    psi k d * q^(k:ℝ) * d = q^(k:ℝ) - ((1-d)*q)^(k:ℝ) := by
  rw [psi,ite_eq_right hd.1.ne',Real.mul_rpow (sub_nonneg.mpr hd.2) hq,mul_right_comm,
    div_mul_cancel₀ _ hd.1.ne']
  ring


lemma psi_dslope (k : ℚ) (d : ℝ) :
    psi k d = dslope (fun x : ℝ => x^(k:ℝ)) 1 (1-d) := by
  by_cases hd : d = 0
  · subst d
    rw [sub_zero,dslope_same,(Real.hasDerivAt_rpow_const (p := (k:ℝ)) (Or.inl one_ne_zero)).deriv]
    simp [psi]
  rw [dslope_of_ne _ (by intro h; exact hd (by linarith) : 1-d ≠ 1),slope_def_field,psi,ite_eq_right hd,Real.one_rpow]
  rw [show 1-d-1 = -d by ring,div_neg,← neg_div,neg_sub]

lemma psi_diff (hk : 1 ≤ k) (d : ℝ) : DifferentiableAt ℝ (psi k) d := by
  have hu : DifferentiableAt ℝ (fun x : ℝ => 1-x) d :=
    (differentiableAt_const _).sub differentiableAt_id
  by_cases hd : d = 0
  · rw [show psi k = _ from funext (psi_dslope k)]
    apply DifferentiableAt.comp d _ hu
    suffices 0 < 1-d from ((real_power_analytic this (k:ℝ)).dslope 1).differentiableAt
    simp [hd]
  have he := (Real.hasDerivAt_rpow_const
    (x := 1-d) (Or.inr (by exact_mod_cast hk : (1:ℝ) ≤ k))).differentiableAt.comp d hu
  apply ((differentiableAt_const (1:ℝ)).sub he |>.div differentiableAt_id hd).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hd] with x hx
  simp [psi,hx]

lemma psi_local (hk : 1 ≤ k) (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝 d, |psi k u-psi k d| ≤ C*|u-d| := by
  obtain ⟨C,hC,he⟩ := (psi_diff hk d).isBigO_sub.exists_pos
  exact ⟨C,hC,he.bound⟩

end RayHeight
end STLC3
