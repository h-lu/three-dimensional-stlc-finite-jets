/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeightedOrder
public import STLC3.Depress
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial Companion

lemma root_order {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    ∃ v, v ≠ 0 ∧ Leading (rootMultiplicity a p) (fun y => p.eval (y+a)) v := by
  obtain ⟨q,he,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  refine ⟨q.eval a, fun h => hq (dvd_iff_isRoot.mpr h),fun y => q.eval (y+a),?_,?_,?_⟩
  · exact (Family.const q).evaluation (analyticAt_id.fun_add analyticAt_const)
  · simp
  · refine Eventually.of_forall ?_
    intro y
    dsimp only
    conv => lhs; rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_right]
    rfl

lemma Family.shifted {p : ℝ → ℝ[X]} (hp : Family p) (a : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => (p z.1).eval (z.2 + a)) 0 :=
  (hp.compose (u := Prod.fst) (analytic_fst (0:ℝ × ℝ)) rfl).evaluation
    ((analytic_snd _).fun_add analyticAt_const)

variable {d : ℕ} {α : Type*} {l : Ultrafilter α} {x y : α → ℝ}

lemma root_bound (c : Coeff d) {r : ℝ} (h : poly c r = 0) : ‖r‖ < ‖c‖ + 1 := by
  have hr : (monicPoly c).IsRoot r := (monic_eval c r).trans h
  have hb := hr.norm_lt_cauchyBound (monic_monic c).ne_zero
  rw [cauchyBound,degree_monic,(monic_monic c).leadingCoeff,nnNorm_one,div_one] at hb
  change ((‖r‖₊ : ℝ≥0) : ℝ) < ((‖c‖₊ : ℝ≥0) : ℝ) + 1
  rw [← NNReal.coe_one,← NNReal.coe_add,NNReal.coe_lt_coe]
  apply hb.trans_le
  apply add_le_add_left
  apply Finset.sup_le
  intro i hi
  let j : Fin d := ⟨i,Finset.mem_range.mp hi⟩
  rw [monic_coeff c j]
  exact nnNorm_le_pi_nnNorm _ _

lemma root_limit {q : ℝ → Coeff d} (hq : ∀ i, AnalyticAt ℝ (fun x => q x i) 0)
    (hx : Tendsto x l (𝓝 (0:ℝ))) (h : ∀ᶠ i in l, poly (q (x i)) (y i) = 0) :
    ∃ a, Tendsto y l (𝓝 a) := by
  have hc : ContinuousAt q 0 := continuousAt_pi.mpr (fun i => (hq i).continuousAt)
  have ht := (hc.norm.tendsto.comp hx).eventually_le_const
    (show ‖q 0‖ < ‖q 0‖+1 by linarith)
  have hm : closedBall (0:ℝ) (‖q 0‖+2) ∈ (Ultrafilter.map y l : Filter ℝ) := by
    rw [Ultrafilter.coe_map,mem_map]
    change ∀ᶠ i in l, y i ∈ closedBall (0:ℝ) (‖q 0‖+2)
    filter_upwards [ht,h] with i hi he
    rw [mem_closedBall,dist_zero_right]
    change ‖q (x i)‖ ≤ _ at hi
    linarith [root_bound _ he]
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a,ha⟩

lemma ramify {m : ℕ} (hm : 0 < m) (hx : Tendsto x l (𝓝[>] (0:ℝ))) :
    ∃ s : α → ℝ, Tendsto s l (𝓝[>] (0:ℝ)) ∧ ∀ᶠ i in l, x i = (s i)^m := by
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp hx
  refine ⟨fun i => x i ^ (m:ℝ)⁻¹,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,?_⟩
  · have hp : 0 < (m:ℝ)⁻¹ := by positivity
    have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h
    exact h.comp ht
  · exact hpos.mono (fun i hi => Real.rpow_pos_of_pos hi _)
  · exact hpos.mono (fun i hi => (Real.rpow_inv_natCast_pow (le_of_lt hi) hm.ne').symm)

end Sturm
end STLC3
