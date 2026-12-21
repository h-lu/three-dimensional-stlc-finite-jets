/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RemoveSlope
import Mathlib.Tactic.LinearCombination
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



variable {d N k : ℕ} {C t r u v : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}

open Tame Tame.Radius RayHeight
variable {A V U : ℝ × ℝ → ℝ} {j : ℚ} {e : ℕ}


def gap (f g : ℝ → ℝ) (d N : ℕ) (t : ℝ) := (g (t^d)-f (t^d))/t^(d*N)

lemma gap_prod (f g : ℝ → ℝ) (d N : ℕ) (ht : 0 < t) :
    t^(d*N)*gap f g d N t = g (t^d)-f (t^d) := mul_div_cancel₀ _ (pow_pos ht _).ne'

lemma gap_deriv (hd : 0 < d) (hn : 0 < N) (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (t^d)) (hg : DifferentiableAt ℝ g (t^d)) :
    DifferentiableAt ℝ (gap f g d N) t ∧
      (t * deriv (gap f g d N) t + d*N*gap f g d N t)*t^(d*N) =
        d*t^d*(deriv g (t^d)-deriv f (t^d)) := by
  have he := (hg.hasDerivAt.sub hf.hasDerivAt).comp t (hasDerivAt_pow d t)
  have hu : DifferentiableAt ℝ (gap f g d N) t :=
    he.differentiableAt.div (hasDerivAt_pow (d*N) t).differentiableAt (pow_pos ht _).ne'
  refine ⟨hu,?_⟩
  have hh := ((hasDerivAt_pow (d*N) t).mul hu.hasDerivAt).congr_of_eventuallyEq
    (f₁ := fun x => g (x^d)-f (x^d))
    ((eventually_gt_nhds ht).mono fun _ h => (gap_prod f g d N h).symm)
  have h := hh.unique he
  rw [Nat.cast_mul] at h
  have h₁ : t^(d-1)*t = t^d := by rw [← pow_succ,Nat.sub_add_cancel hd]
  have h₂ : t^(d*N-1)*t = t^(d*N) := by rw [← pow_succ,Nat.sub_add_cancel (Nat.mul_pos hd hn)]
  linear_combination t * h + d * (deriv g (t^d)-deriv f (t^d)) * h₁ -
    d*N*gap f g d N t * h₂

lemma gap_identity (hd : 0 < d) (hn : 0 < N) (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (t^d)) (hg : DifferentiableAt ℝ g (t^d))
    (A : ℝ × ℝ → ℝ) :
    (t * deriv (gap f g d N) t + d*N*gap f g d N t -
      d * slope A f N (t^d,gap f g d N t))*t^(d*N) =
        d*t^d*(deriv g (t^d)-A (t^d,g (t^d))) := by
  have hw : window A f N (t^d,gap f g d N t) = A (t^d,g (t^d)) := by
    dsimp only [window]
    rw [← pow_mul,gap_prod f g d N ht,add_sub_cancel]
  rw [sub_mul,(gap_deriv hd hn ht hf hg).2,slope,hw]
  dsimp only
  rw [← pow_mul,mul_assoc _ (_/_) _,div_mul_cancel₀ _ (pow_pos ht _).ne']
  ring


lemma gap_limit (hd : 0 < d)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), |g r-f r| ≤ r^(N+1)) :
    Tendsto (gap f g d N) (𝓝[>] 0) (𝓝 0) := by
  unfold gap
  simpa only [Function.comp_def,pow_mul] using
    (negligible (f := fun r => g r-f r) he).comp (powers hd)

lemma Residual.accurate (hd : 0 < d) (hn : 0 < N) (hf : one.known f) (hg : one.known g)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), |g r-f r| ≤ r^(N+1))
    (hb : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 → slope A f N (p.1^d,p.2) = B p)
    (h : Residual A (k+N) g) :
    Accurate B d N k (gap f g d N) := by
  have ht := gap_limit hd he
  have hp : Tendsto (fun t => (t,gap f g d N t)) (𝓝[>] 0) (𝓝 (0:ℝ × ℝ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ht
  refine ⟨by simp [gap,zero_pow (Nat.mul_pos hd hn).ne'],ht,?_⟩
  filter_upwards [(powers hd).eventually h,(powers hd).eventually (regular.scalar hf),
    (powers hd).eventually (regular.scalar hg),hp.eventually hb,Ioo_mem_nhdsGT one_pos]
    with t herr hf hg hb ht
  have hi := gap_identity hd hn ht.1 hf.differentiableAt hg.differentiableAt A
  refine ⟨(gap_deriv hd hn ht.1 hf.differentiableAt hg.differentiableAt).1,?_⟩
  rw [← hb ht.1]
  have hu := pow_pos ht.1 (d*N)
  apply le_of_mul_le_mul_right _ hu
  rw [← abs_of_pos hu,← abs_mul,hi,abs_mul,abs_of_pos hu,
    abs_of_pos (mul_pos (by positivity : 0 < (d:ℝ)) (pow_pos ht.1 d))]
  apply (mul_le_mul_of_nonneg_left herr (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _))).trans
  rw [pow_add,← pow_mul,← pow_mul]
  calc
    _ = d * (t^d*t^(d*k)) * t^(d*N) := by ring
    _ ≤ _ := by
      have hh := (mul_le_of_le_one_left (pow_nonneg ht.1.le (d*k))
        (pow_le_one₀ ht.1.le ht.2.le (n := d))).trans
          (pow_le_pow_of_le_one ht.1.le ht.2.le (Nat.le_mul_of_pos_left k hd))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
        (Nat.cast_nonneg _)) hu.le

end Singular
end STLC3
