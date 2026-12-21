/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularSolution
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

open intervalIntegral

lemma integral_error (hd : 0 < d) (hN : 0 < N) {q : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hq : Continuous q)
    (h : ∀ v ∈ Ioo (0:ℝ) 1, ∃ w, HasDerivAt f w v ∧
      |w-q v| ≤ weight d N v * C) :
    |f 1 - f 0 - (∫ v in (0:ℝ)..1, q v)| ≤ C/N := by
  let b := fun v => weight d N v * C
  have hb : Continuous b := (weight_cont d N).mul continuous_const
  have hh (v) (hv : v ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt f (deriv f v) (Ioi v) v ∧ |deriv f v-q v| ≤ b v := by
    obtain ⟨w,hw,he⟩ := h v hv
    rw [hw.deriv]
    exact ⟨hw.hasDerivWithinAt,he⟩
  have hl := integral_le_sub_of_hasDeriv_right_of_le zero_le_one hf
    (fun v hv => (hh v hv).1) (φ := fun x => q x-b x) (hq.sub hb).integrableOn_Icc
    (fun v hv => by linarith only [(abs_le.mp (hh v hv).2).1])
  have hu := sub_le_integral_of_hasDeriv_right_of_le zero_le_one hf
    (fun v hv => (hh v hv).1) (φ := fun x => q x+b x) (hq.add hb).integrableOn_Icc
    (fun v hv => by linarith only [(abs_le.mp (hh v hv).2).2])
  rw [integral_sub (hq.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at hl
  rw [integral_add (hq.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at hu
  have he : (∫ v in (0:ℝ)..1, b v) = C/N := weight_integral hd hN C
  rw [abs_le]
  constructor <;> linarith only [he,hl,hu]

lemma weighted_error (hd : 0 < d) (hN : 0 < N) {q : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hq : Continuous q)
    (h : ∀ v ∈ Ioo (0:ℝ) 1, ∃ w, HasDerivAt f w v ∧
      |v*w + d*N*f v - d*q v| ≤ d*C) :
    |f 1 - (∫ v in (0:ℝ)..1, weight d N v * q v)| ≤ C/N := by
  have hn := Nat.mul_pos hd hN
  have hh := integral_error (C := C) hd hN
    (f := fun x => x^(d*N)*f x) (q := fun x => weight d N x*q x)
    ((continuousOn_id.pow _).mul hf) ((weight_cont _ _).mul hq)
  simp only [one_pow,one_mul,zero_pow hn.ne',zero_mul,sub_zero] at hh
  apply hh
  intro v hv
  obtain ⟨w,hw,he⟩ := h v hv
  refine ⟨_,(hasDerivAt_pow (d*N) v).mul hw,?_⟩
  rw [Nat.cast_mul,show v^(d*N) = v^(d*N-1)*v by
    rw [← pow_succ,Nat.sub_add_cancel hn]]
  simp only [weight]
  have he' := mul_le_mul_of_nonneg_left he (pow_nonneg hv.1.le (d*N-1))
  rw [← abs_of_nonneg (pow_nonneg hv.1.le (d*N-1)),← abs_mul] at he'
  rw [abs_of_nonneg (pow_nonneg hv.1.le (d*N-1))] at he'
  convert he' using 1 <;> ring_nf


variable {δ : ℝ} {W : Track}

def Lip (B : ℝ × ℝ → ℝ) (δ C : ℝ) :=
  ∀ s ∈ Icc 0 δ, ∀ x : ℝ, |x| ≤ δ → ∀ y : ℝ, |y| ≤ δ →
    |B (s,x)-B (s,y)| ≤ C*|x-y|

def Accurate (B : ℝ × ℝ → ℝ) (d N k : ℕ) (f : ℝ → ℝ) :=
  f 0 = 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧
  ∀ᶠ s in 𝓝[>] (0:ℝ), DifferentiableAt ℝ f s ∧
    |s * deriv f s + d*N*f s - d*B (s,f s)| ≤ d*s^k

lemma Equation.compare (hd : 0 < d) (hC : 0 ≤ C) (hN : C+1 ≤ N)
    (hl : Lip B δ C) (hb : B 0 = 0) (ht : t ∈ Ioc 0 δ)
    (hw : Equation B d N t W) (hw' : ‖W‖ ≤ δ)
    (hf : ContinuousOn f (Icc 0 t)) (hf₀ : f 0 = 0)
    (he : ∀ s ∈ Ioc 0 t, |f s| ≤ δ ∧ DifferentiableAt ℝ f s ∧
      |s * deriv f s + d*N*f s - d*B (s,f s)| ≤ d*t^k)
    (x : UnitTime) (hx : x.val = 1) :
    |f t - W x| ≤ t^k := by
  obtain ⟨Q,hQ,hW⟩ := hw
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have htx (y : UnitTime) : t*y.val ∈ Icc 0 t :=
    ⟨mul_nonneg ht.1.le y.property.1,mul_le_of_le_one_right ht.1.le y.property.2⟩
  let P : Track := ⟨fun y => f (t*y.val),hf.comp_continuous
    (show Continuous (fun y : UnitTime => t*y.val) by fun_prop) htx⟩
  let D := t^k+C*‖P-W‖
  have hp : 0 ≤ t^k := pow_nonneg ht.1.le _
  have hh : ‖P-W‖ ≤ D/N := by
    apply (ContinuousMap.norm_le _ (div_nonneg (add_nonneg hp (mul_nonneg hC
      (norm_nonneg _))) (by positivity))).mpr
    intro y
    have hs (v) (hv : v ∈ Icc (0:ℝ) 1) : v*y.val ∈ UnitTime :=
      ⟨mul_nonneg hv.1 y.property.1,(mul_le_of_le_one_right hv.1 y.property.2).trans hv.2⟩
    let F := fun v : ℝ => f (t*(v*y.val))
    have hF : ContinuousOn F (Icc 0 1) :=
      hf.comp (show ContinuousOn (fun v : ℝ => t*(v*y.val)) (Icc 0 1) by fun_prop)
        (fun v hv => htx ⟨_,hs _ hv⟩)
    have hq : Continuous (fun v : ℝ => extPath Q (v*y.val)) :=
      (extPath_cont Q).comp (continuous_id.mul continuous_const)
    rw [ContinuousMap.sub_apply,Real.norm_eq_abs,show P y = F 1 by simp [P,F],congrArg (fun u : Track => u y) hW]
    apply weighted_error hd hn hF hq
    intro v hv
    let z : UnitTime := ⟨v*y.val,hs v ⟨hv.1.le,hv.2.le⟩⟩
    let s := t*z.val
    have hs' := htx z
    have h₁ : |W z| ≤ δ := (W.norm_coe_le_norm z).trans hw'
    have hdv : ∃ w : ℝ, HasDerivAt F w v ∧ |f s| ≤ δ ∧
        |v*w + d*N*f s - d*B (s,f s)| ≤ d*t^k := by
      rcases y.property.1.eq_or_lt with h|h
      · have hz : s = 0 := by simp [s,z,← h]
        have hF' : F = fun _ => 0 := by ext; simp [F,← h,hf₀]
        refine ⟨0,by rw [hF']; exact hasDerivAt_const _ _,?_⟩
        simp only [hz,hf₀,← Prod.zero_eq_mk,hb,mul_zero,zero_add,sub_zero,abs_zero]
        exact ⟨ht.1.le.trans ht.2,mul_nonneg (Nat.cast_nonneg d) hp⟩
      have hpos : 0 < s := mul_pos ht.1 (mul_pos hv.1 h)
      obtain ⟨hf,hd,hh⟩ := he s ⟨hpos,hs'.2⟩
      have hder : HasDerivAt (fun u => t*(u*y.val)) (t*y.val) v := by
        simpa using (((hasDerivAt_id' v).mul_const y.val).const_mul t)
      refine ⟨_,hd.hasDerivAt.comp v hder,hf,?_⟩
      rwa [show v*(deriv f s*(t*y.val)) = s*deriv f s by dsimp [s,z]; ring]
    obtain ⟨w,hw,hδ,herr⟩ := hdv
    refine ⟨w,hw,?_⟩
    rw [extPath,projIcc_of_mem _ z.property,hQ]
    change |v*w + d*N*f s - d*B (s,W z)| ≤ d*D
    have h₂ := hl s ⟨hs'.1,hs'.2.trans ht.2⟩ (f s) hδ (W z) h₁
    have h₃ : |f s-W z| ≤ ‖P-W‖ := (P-W).norm_coe_le_norm z
    apply (abs_sub_le _ (d*B (s,f s)) _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
    exact (add_le_add herr (mul_le_mul_of_nonneg_left
      (h₂.trans (mul_le_mul_of_nonneg_left h₃ hC)) (Nat.cast_nonneg _))).trans
      (by unfold D; rw [mul_add])
  have hu := (le_div_iff₀ (by positivity : 0 < (N:ℝ))).mp hh
  have he' : ‖P-W‖ ≤ t^k := by
    unfold D at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hN (norm_nonneg (P-W))]
  have hx' : |f (t*x.val)-W x| ≤ ‖P-W‖ := (P-W).norm_coe_le_norm x
  rw [hx,mul_one] at hx'
  exact hx'.trans he'

end Singular
end STLC3
