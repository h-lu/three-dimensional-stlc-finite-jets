/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PoleWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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


lemma chain_euler (hd : 0 < d) (hf : one.known f)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = g s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s^d * deriv f (s^d) = s * deriv g s / d := by
  filter_upwards [localize he,(powers hd).eventually (regular.scalar hf)]
    with s he hs
  have hh := hs.differentiableAt.hasDerivAt.comp s (hasDerivAt_pow d s)
  change HasDerivAt (fun t => f (t^d)) (deriv f (s^d)*((d:ℝ)*s^(d-1))) s at hh
  have h : (fun t => f (t^d)) =ᶠ[𝓝 s] g := he
  rw [← h.deriv_eq,hh.deriv,eq_div_iff (by positivity : (d:ℝ) ≠ 0)]
  have hi : s^(d-1)*s = s^d := by rw [← pow_succ,Nat.sub_add_cancel hd]
  linear_combination -d * deriv f (s^d) * hi

def window (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (N : ℕ) (z : ℝ × ℝ) :=
  A (z.1,f z.1 + z.1^N*z.2)

def slope (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (N : ℕ) (z : ℝ × ℝ) :=
  (z.1*window A f N z - z.1*deriv f z.1)/z.1^N

lemma pole_slope_aux (hd : 0 < d) (hf : one.known f)
    (hg : AnalyticAt ℝ g 0) (he : ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = g s)
    (hp : Pole (window A f N) d k) : Pole (slope A f N) d (k+d*N) := by
  obtain ⟨U,hU,hp⟩ := hp
  have ht := chain_euler hd hf he
  rw [eventually_nhdsWithin_iff] at ht
  let G := fun s => s * deriv g s / d
  have hG : AnalyticAt ℝ G 0 :=
    (analyticAt_id.fun_mul hg.deriv).fun_div analyticAt_const (by positivity)
  have h₁ := analytic_fst (0 : ℝ × ℝ)
  refine ⟨_,((h₁.fun_pow d).fun_mul hU).fun_sub
    ((h₁.fun_pow k).fun_mul (hG.comp_of_eq h₁ rfl)),?_⟩
  filter_upwards [hp,continuousAt_fst.eventually ht] with p hp ht hs
  change p.1^(k+d*N)*((p.1^d*window A f N (p.1^d,p.2)-p.1^d*deriv f (p.1^d))/(p.1^d)^N) =
    p.1^d * U p - p.1^k*G p.1
  rw [ht hs,← hp hs,pow_add,pow_mul]
  unfold G
  field_simp

theorem pole_slope (hf : one.known f) (ht : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : 0 < d) (hp : Pole (window A f N) d k) :
    ∃ d k : ℕ, 0 < d ∧ Pole (slope A f N) d k := by
  obtain ⟨e,he,g,hg,_,he'⟩ := scalar_reparam hf ht
  let G := fun t : ℝ => g (t^d)
  have ha : AnalyticAt ℝ G 0 := hg.comp_of_eq (analyticAt_id.fun_pow d) (zero_pow hd.ne')
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), f (t^(e*d)) = G t := by
    filter_upwards [(powers hd).eventually he'] with t ht
    rwa [Nat.mul_comm,pow_mul]
  have hn := Nat.mul_pos he hd
  exact ⟨_,_,hn,pole_slope_aux hn hf ha hh (hp.reindex he)⟩

end Singular
end STLC3
