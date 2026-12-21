/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

namespace Strip
variable (S : Strip V T)
include S

lemma offset_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in box V ℝ,
      let D := T z.1
      |D.offset z.2| ≤ K * |D.gap| ∧ |D.balance z.2| ≤ K * |D.gap| := by
  obtain ⟨C,hC,hc⟩ := S.offset.estimate
  obtain ⟨M,hM,hm⟩ := S.F_bound
  refine ⟨C+M*C,by positivity,?_⟩
  filter_upwards [hc,tendsto_fst.eventually hm,pack_analytic S.regular.height,
    pack_analytic S.beta] with z ho hf hh hb
  let D := T z.1
  have he : dot (eval T Track.offset) z = deriv D.H z.2 - deriv D.B z.2 :=
    (hh.differentiableAt.hasDerivAt.sub hb.differentiableAt.hasDerivAt).deriv
  change |D.offset z.2| + |dot (eval T Track.offset) z| ≤ C * |D.gap| at ho
  rw [he] at ho
  have h₁ := (le_add_of_nonneg_right (abs_nonneg _)).trans ho
  have h₂ := (le_add_of_nonneg_left (abs_nonneg _)).trans ho
  change |D.offset z.2| ≤ _ ∧ |D.balance z.2| ≤ _
  rw [Track.balance,abs_mul,add_mul]
  exact ⟨h₁.trans (le_add_of_nonneg_right (by positivity)),
    (mul_le_mul hf h₂ (abs_nonneg _) hM.le).trans (by rw [← mul_assoc]; exact le_add_of_nonneg_left (by positivity))⟩

lemma auxiliary_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in box V Pair,
      let D := T z.1
      |D.adjust z.2| ≤ K ∧
      |D.gap * D.adjust z.2 - D.balance z.2.1| ≤ K*(D.fee + |D.diff z.2|) := by
  obtain ⟨C,hC,hc⟩ := S.mismatch
  obtain ⟨K,hK,hk⟩ := S.offset_bounds
  have hs : Tendsto (fun z : β × Pair => z.2.2) (box V Pair) (𝓝 0) :=
    (continuous_snd.tendsto _).comp tendsto_snd
  let J := K+2
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨2+C*J+J+C,by positivity,?_⟩
  filter_upwards [hc,(first_limit V).eventually hk,tendsto_fst.eventually S.fee,
    hs.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)] with z he ho hf hv
  let D := T z.1
  have hb : |D.balance z.2.1| ≤ J*|D.gap| := ho.2.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (abs_nonneg _))
  have hd : |D.diff z.2| ≤ J*|D.gap| := by
    have h₁ : |1+z.2.2| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg D.gap)
    rw [show D.diff z.2 = D.gap*(1+z.2.2) - D.offset z.2.1 by
      rw [Track.diff,Track.lift,Track.offset]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hh : |D.offset z.2.1| ≤ K*|D.gap| := ho.1
    unfold J
    linarith only [h₂,hh]
  refine ⟨(D.adjust_bound hJ hC hf he.1 hd hb).trans (le_add_of_nonneg_right hC.le),
    (D.error_bound hJ hC hf he.1 hb).trans ?_⟩
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hf.le)
    (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))

lemma rhs_bound : ∃ C : ℝ, ∀ᶠ z in box V Pair, |eval T Track.rhs z| ≤ C := by
  obtain ⟨C,_,hc⟩ := S.auxiliary_bounds
  exact ⟨C,(S.scale_limit.eventually hc).mono fun _ hz => hz.1⟩

end Strip
end Comparison
end STLC3
