/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BalancedSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

namespace ScaledPair
variable (A : ScaledPair f u s j k E)

open Turn
variable {M σ L H : α → ℝ} {Z : Field} {V W : α → E → E}
    {π : E →L[ℝ] Plane} {J : α → E} {p : E →L[ℝ] ℝ}

variable {σ₀ L₀ H₀ : ℝ}

lemma expense_limit
    (hi : Tendsto (fun a => f.toll (s a) j * A.d j a / M a) (u : Filter α) (𝓝 0))
    (hk : Tendsto (fun a => f.toll (s a) k * A.d k a / M a) (u : Filter α) (𝓝 0))
    (hl : Tendsto L (u : Filter α) (𝓝 L₀)) (hh : Tendsto H (u : Filter α) (𝓝 H₀)) :
    Tendsto (fun a => (A.variation σ L H).expense f s a / M a) (u : Filter α) (𝓝 0) := by
  have ht := (hi.mul hl.abs).add (hk.mul hh.abs)
  rw [zero_mul,zero_mul,zero_add] at ht
  apply ht.congr'
  filter_upwards [A.pos j (left_mem_Icc.mpr A.lt.le),A.pos k (right_mem_Icc.mpr A.lt.le)]
    with a hi hk
  simp only [Switch.expense,variation,abs_mul,abs_of_pos hi,abs_of_pos hk]
  ring

lemma variation_bound
    (hσ : Tendsto σ (u : Filter α) (𝓝 σ₀)) (hl : Tendsto L (u : Filter α) (𝓝 L₀))
    (hh : Tendsto H (u : Filter α) (𝓝 H₀)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ a in u, |(A.variation σ L H).l a|+|(A.variation σ L H).h a| ≤ R ∧
      |(A.variation σ L H).σ a| ≤ R * 1 := by
  obtain ⟨d,hd⟩ := (A.field j (left_mem_Icc.mpr A.lt.le)).scale
  obtain ⟨e,he⟩ := (A.field k (right_mem_Icc.mpr A.lt.le)).scale
  let R := |d*L₀| + |e*H₀| + |σ₀| + 1
  have ht := (((hd.mul hl).abs.add (he.mul hh).abs).add hσ.abs).eventually_le_const
    (lt_add_one _)
  refine ⟨R,by unfold R; positivity,?_⟩
  filter_upwards [ht] with a ha
  simp only [variation,mul_one]
  unfold R
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans ha,
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ha⟩

lemma diagonal_limit [CompleteSpace E]
    (hp : Tendsto (A.dual M) (u : Filter α) (𝓝 p))
    (hσ : Tendsto σ (u : Filter α) (𝓝 σ₀)) (hl : Tendsto L (u : Filter α) (𝓝 L₀))
    (hh : Tendsto H (u : Filter α) (𝓝 H₀)) :
    Tendsto (fun a => (A.variation σ L H).diagonal f s a / M a)
      (u : Filter α) (𝓝 (L₀ * H₀ * p (A.comm j))) := by
  have ht := ((hl.mul hh).mul (A.skew_limit hp (left_mem_Icc.mpr A.lt.le))).sub
    (hσ.mul (hh.mul (A.between_limit hp)))
  rw [mul_zero,mul_zero,sub_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun a => by simp only [Switch.diagonal,variation]; ring

lemma violation [CompleteSpace E]
    (hp : Tendsto (A.dual M) (u : Filter α) (𝓝 p))
    (hi : Tendsto (fun a => f.toll (s a) j * A.d j a / M a) (u : Filter α) (𝓝 0))
    (hk : Tendsto (fun a => f.toll (s a) k * A.d k a / M a) (u : Filter α) (𝓝 0))
    (hσ : Tendsto σ (u : Filter α) (𝓝 σ₀)) (hl : Tendsto L (u : Filter α) (𝓝 L₀))
    (hh : Tendsto H (u : Filter α) (𝓝 H₀)) (hlt : L₀ * H₀ < 0)
    (hq : 0 < p (A.comm j)) :
    (A.variation σ L H).Fails f u s (fun _ => 1) M := by
  have ht := A.diagonal_limit hp hσ hl hh
  have hb := mul_neg_of_neg_of_pos hlt hq
  obtain ⟨z,hz,hz'⟩ := exists_between hb
  refine ⟨by simpa only [mul_one] using A.expense_limit (σ := σ) hi hk hl hh,
    -z,neg_pos.mpr hz',?_⟩
  simpa only [neg_neg] using ht.eventually_lt_const hz

end ScaledPair
end Hierarchy.Family
end STLC3
