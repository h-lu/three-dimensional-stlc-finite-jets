/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BackFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Twin.Scale

lemma Outer.back_limit (ha : Outer k C A H) (D : Channel F X i) (hv : InCube v) :
    Tendsto (D.back hv A H) stageNear (𝓝 0) := by
  have ht : Tendsto (fun p : Pair => (-p.2,D.target A H p.1)) stageNear (𝓝 0) :=
    (by simpa only [neg_zero] using! stage_length.neg : Tendsto (fun p => -p.2) stageNear (𝓝 0)
    ).prodMk_nhds ((D.target_limit ha.close₀ ha.finite).comp stage_time)
  simpa using! D.Y.analytic.continuousAt.tendsto.comp ((X.evolve_tendsto hv).comp ht)

lemma packed_small (hk : 0 < k) :
    ∀ᶠ p in 𝓝 (0:Space), 0 < p.1 → ‖pack k p‖ ≤ p.1 := by
  have ha : Tendsto (@Prod.fst ℝ Pair) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  have hb : Tendsto (@Prod.snd ℝ Pair) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
  filter_upwards [ha.eventually_le_const one_pos,hb.norm.eventually_le_const
    (by simp : ‖(0:Pair)‖ < 1)] with p hx hp h
  rw [pack,Prod.norm_def,Real.norm_eq_abs,abs_of_pos h,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos h _)]
  exact max_le le_rfl ((mul_le_of_le_one_right (by positivity) hp).trans
    (by simpa using pow_le_pow_of_le_one h.le hx hk))


namespace Outward
variable (O : D.Outward v k c e) (hv : InCube v)
include O

lemma back_pack (ha : Outer k C A H) :
    ∃ U : Pair → Space, Tendsto U stageNear (𝓝 0) ∧ ∀ᶠ p in stageNear,
      D.back hv A H p = pack k (U p) ∧ A p.1/2 < (U p).1 ∧ 0 < (U p).1 := by
  obtain ⟨R,V,hR,hV,he⟩ := O.back_scale hv ha
  refine ⟨fun p => (A p.1*R p,((R p)^k)⁻¹ • V p),?_,?_⟩
  · have h₁ := (ha.close₀.comp stage_time).mul hR
    have h₂ := ((hR.pow k).inv₀ (by simp)).smul hV
    simpa only [zero_mul,smul_zero] using! h₁.prodMk_nhds h₂
  filter_upwards [he,stage_time.eventually ha.pos,
    hR.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with p he hp hr
  have hh : 0 < R p := by linarith
  refine ⟨Prod.ext he.1 ?_,?_,mul_pos hp hh⟩
  · change (D.back hv A H p).2 = (A p.1*R p)^k • ((R p)^k)⁻¹ • V p
    rw [he.2,smul_smul,mul_pow,mul_inv_cancel_right₀ (pow_pos hh _).ne']
  · simpa only [mul_one_div] using mul_lt_mul_of_pos_left hr hp

lemma back_speed (ha : Outer k C A H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in stageNear, let w := D.back hv A H p
      A p.1/2 < w.1 ∧ 0 < w.1 ∧ |D.longitudinal v w| ≤ K*w.1 ∧
        c/2*w.1^k ≤ D.across v w := by
  obtain ⟨K,hK,hh⟩ := D.long_bound O.rest
  obtain ⟨U,hU,he⟩ := O.back_pack hv ha
  obtain ⟨S,_,_,_,hs⟩ := O.unit_slope
  refine ⟨K,hK,?_⟩
  filter_upwards [he,hU.eventually hs,hU.eventually (packed_small O.pos),
    (ha.back_limit D hv).eventually hh] with p he hs hp hh
  dsimp only
  rw [he.1] at hh ⊢
  exact ⟨he.2.1,he.2.2,hh.trans (mul_le_mul_of_nonneg_left (hp he.2.2) hK),(hs he.2.2).1⟩

end Outward
end Channel
end MonotoneChart
end STLC3
