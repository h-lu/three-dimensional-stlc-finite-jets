/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame
namespace RayHeight
variable {f : ℝ → ℝ} {a b : ℝ} {k : ℚ}

lemma power_zero (ha : 0 < a) : Tendsto (fun x : ℝ => x^a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow ha.ne'] using
    (Real.continuousAt_rpow_const (0:ℝ) a (.inr ha.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

lemma power_lt (hab : a < b) (C : ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), C*x^b < x^a := by
  have ht := (power_zero (sub_pos.mpr hab)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const one_pos,self_mem_nhdsWithin] with x hx hp
  change 0 < x at hp
  rw [Real.rpow_sub hp,← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos hp _),one_mul] at hx
  exact hx

lemma rational_func (k : ℚ) : Func (fun x : ℝ => if 0 < x then x^(k:ℝ) else 0) := by
  intro α l K x hx
  apply K.tuple_scalar
  rcases K.dichotomy hx.scalar (K.const 0) with he|he
  · exact K.congr (K.const 0) (he.mono fun _ ha => (ite_eq_right ha.not_gt).symm)
  exact K.congr (K.root_pos hx.scalar he k) (he.mono fun _ ha => (ite_eq_left ha).symm)

lemma Puiseux.of_known (h : Radius.one.known f) (ht : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hz : f 0 = 0) : Puiseux f := by
  obtain ⟨n,hn,u,hu,h₀,he⟩ := Radius.root_analytic h ht
  exact ⟨n,u,hn,hu,hz,h₀,he⟩

lemma Puiseux.power (hk : 0 < k) : Puiseux (fun x : ℝ => x^(k:ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  exact of_known (Radius.one.root_pos Radius.identity eventually_mem_nhdsWithin k)
    (power_zero hk') (Real.zero_rpow hk'.ne')

lemma Puiseux.mul_const (hf : Puiseux f) (c : ℝ) : Puiseux (fun x => c*f x) :=
  of_known (Radius.one.mul (Radius.one.const c) hf.known) (by simpa using hf.limit.const_mul c)
    (by simp [hf.zero])

lemma power_secants (hk : 0 < k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ d ∈ Icc (0:ℝ) 1,
      c*d*r^(k:ℝ) ≤ r^(k:ℝ) - ((1-d)*r)^(k:ℝ) ∧
      r^(k:ℝ) - ((1-d)*r)^(k:ℝ) ≤ C*d*r^(k:ℝ) := by
  have hn := k.den_pos
  have hj : 0 < k.num := Rat.num_pos.mpr hk
  have hj' : 0 < k.num.toNat := by omega
  have he : (k:ℝ) = (k.num.toNat:ℝ) / k.den := by
    rw [Rat.cast_def,← Int.cast_natCast k.num.toNat,Int.toNat_of_nonneg hj.le]
  refine ⟨(k.den:ℝ)⁻¹,k.num.toNat,by positivity,by positivity,?_⟩
  intro r hr d hd
  rw [he,inv_mul_eq_div]
  exact power_change hn hj' hr hd
end RayHeight
end STLC3
