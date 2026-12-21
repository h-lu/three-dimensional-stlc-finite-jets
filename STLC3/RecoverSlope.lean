/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NormalizedError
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


lemma recover_gap {ufun : ℝ → ℝ} (hd : 0 < d)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), |gap f g d N t - ufun t| ≤ t^(d*k)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |g r - (f r + r^N * ufun (root d r))| ≤ r^k := by
  apply small_powers hd
  filter_upwards [h,Ioo_mem_nhdsGT one_pos] with t h ht
  rw [pow_root hd ht.1.le,← pow_mul,← pow_mul,← sub_sub,← gap_prod f g d N ht.1,← mul_sub,
    abs_mul,abs_of_pos (pow_pos ht.1 _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)).trans h

/-- An arbitrarily accurate family near the chosen centre determines
one convergent germ. The order needed in the original residual can
increase when clearing the denominators. -/
theorem recover (hd : 0 < d) (hC : 0 ≤ C) (hN : C+1 ≤ N) (hf : one.known f)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) (he : Residual A N f)
    (hl : PositiveLip (slope A f N) C) (hp : Pole (window A f N) d k) :
    ∃ z : ℝ → ℝ, one.known z ∧ ∀ k : ℕ, ∃ l : ℕ, ∀ g : ℝ → ℝ, one.known g →
      (∀ᶠ r in 𝓝[>] (0:ℝ), |g r-f r| ≤ r^(N+1)) → Residual A l g →
        ∀ᶠ r in 𝓝[>] (0:ℝ), |g r-z r| ≤ r^k := by
  obtain ⟨d,k,hd,hp⟩ := pole_slope hf ht hd hp
  obtain ⟨B,δ,hB,hb,hδ,hL,hb'⟩ := pole_lip hd hC hl he.central hp
  obtain ⟨u,hu,_,hh⟩ := shadow hB hb hd hδ hC hN hL
  have hn : 0 < N := by exact_mod_cast (by linarith : (0:ℝ) < N)
  have hr : one.known (root d) := one.root hd Radius.identity eventually_mem_nhdsWithin
  have hu' := (one.tuple_scalar hr).call ((root_near hd).mono_right nhdsWithin_le_nhds) hu
  refine ⟨_,one.add hf (one.mul (one.pow Radius.identity N) hu'),?_⟩
  intro j
  refine ⟨d*j+N,?_⟩
  intro g hg he hr
  exact recover_gap hd (hh _ _ (hr.accurate hd hn hf hg he hb'))

end Singular
end STLC3
