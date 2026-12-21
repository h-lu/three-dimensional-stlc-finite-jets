/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

def variation (A : ℝ × ℝ → ℝ) (f r : ℝ → ℝ) (s y : ℝ) :=
  (A (s,f s+r s*y) - A (s,f s)) / r s

def shift (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (y s : ℝ) := f s + defect A f s * y

namespace Law
variable (H : Law A)
include H

lemma variation_lip (f g : ℝ → ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x y, |variation A f g s x - variation A f g s y| ≤ |x-y|/4 := by
  filter_upwards [H.lip] with s hs x y
  by_cases h : g s = 0
  · simp [variation,h]; positivity
  rw [variation,variation,← sub_div,sub_sub_sub_cancel_right,abs_div,div_le_iff₀
    (abs_pos.mpr h)]
  have he := hs (f s+g s*x) (f s+g s*y)
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul] at he
  exact he.trans_eq (by ring)

lemma variation_limit (hf : FiniteGerm f) (hg : FiniteGerm g) :
    ∃ L : ℝ → ℝ, (∀ y, Tendsto (fun s => variation A f g s y) (𝓝[>] 0) (𝓝 (L y))) ∧
      L 0 = 0 ∧ ∀ x y, |L x-L y| ≤ |x-y|/4 := by
  have hx (y : ℝ) : ∃ a, Tendsto (fun s => variation A f g s y) (𝓝[>] 0) (𝓝 a) := by
    apply one.limit (one.div (one.sub (H.eval
      (hf.add (hg.mul (FiniteGerm.const y)))).known (H.eval hf).known) hg.known)
      (C := |y|/4)
    filter_upwards [H.variation_lip f g] with s hs
    have hz : variation A f g s 0 = 0 := by simp [variation]
    simpa only [hz,sub_zero] using! hs y 0
  choose L hL using hx
  refine ⟨L,hL,tendsto_nhds_unique (hL 0) ?_,fun x y => ?_⟩
  · simp [variation]
  exact le_of_tendsto ((hL x).sub (hL y)).abs
    ((H.variation_lip f g).mono fun _ hs => hs x y)

omit H in
lemma coefficient {L : ℝ → ℝ} (hb : 0 ≤ x) (h₀ : L 0 = 0)
    (hl : ∀ a b, |L a-L b| ≤ |a-b|/4) :
    ∃ y : ℝ, y ∈ Ico (-2) 0 ∧ 1 + (1+x)*y - L y = 0 := by
  have hc : LipschitzWith 1 L := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    linarith [hl u v,abs_nonneg (u-v)]
  let p := fun y => 1 + (1+x)*y - L y
  have hp : Continuous p := (continuous_const.add
    (continuous_const.mul continuous_id')).sub hc.continuous
  have h₁ : p 0 = 1 := by simp [p,h₀]
  have h₂ : p (-2) ≤ 0 := by
    have ht := hl (-2) 0
    rw [h₀,sub_zero,sub_zero,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
    unfold p
    linarith [neg_le_abs (L (-2))]
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ 0) hp.continuousOn
    (show (0:ℝ) ∈ Icc (p (-2)) (p 0) from ⟨h₂,h₁.symm ▸ zero_le_one⟩)
  exact ⟨y,⟨hy.1,hy.2.lt_of_ne (fun h => by rw [h,h₁] at he; exact one_ne_zero he)⟩,he⟩

lemma finite_shift (hf : FiniteGerm f) (y : ℝ) : FiniteGerm (shift A f y) :=
  hf.add ((H.residual hf).mul (FiniteGerm.const y))

end Law
end Singular
end STLC3
