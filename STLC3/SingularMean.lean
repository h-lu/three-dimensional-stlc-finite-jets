/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Average
public import STLC3.AnalyticContraction
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

abbrev Track := C(UnitTime,ℝ)

variable {d N k : ℕ} {C t r u v : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}


def weight (d N : ℕ) (v : ℝ) := (d:ℝ)*v^(d*N-1)

lemma weight_pos (d N : ℕ) (hv : 0 < v) : 0 ≤ weight d N v := by
  unfold weight
  positivity

lemma weight_cont (d N : ℕ) : Continuous (weight d N) := by unfold weight; fun_prop

lemma weight_integral (hd : 0 < d) (hN : 0 < N) (c : ℝ) :
    (∫ v in (0:ℝ)..1, weight d N v * c) = c/N := by
  have h : 0 < d*N := Nat.mul_pos hd hN
  have he : ((d*N-1:ℕ):ℝ)+1 = d*(N:ℝ) := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h,Nat.cast_mul]
  simp only [weight,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,he]
  field_simp

def integrand (d N : ℕ) (p : Track) (x : UnitTime) (v : ℝ) :=
  weight d N v * extPath p (v*x.val)

lemma integrand_cont (d N : ℕ) (p : Track) :
    Continuous (Function.uncurry (integrand d N p)) :=
  ((weight_cont d N).comp continuous_snd).mul
    ((extPath_cont p).comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst)))

lemma integrand_int (d N : ℕ) (p : Track) (x : UnitTime) :
    IntervalIntegrable (integrand d N p x) volume 0 1 :=
  ((integrand_cont d N p).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

def meanFun (d N : ℕ) (p : Track) : Track where
  toFun x := ∫ v in (0:ℝ)..1, integrand d N p x v
  continuous_toFun := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (integrand_cont d N p) _ _

def meanLinear (d N : ℕ) : Track →ₗ[ℝ] Track where
  toFun := meanFun d N
  map_add' p q := by
    ext x
    have he : integrand d N (p+q) x = integrand d N p x + integrand d N q x := by
      ext v
      simp [integrand,extPath,mul_add]
    change (∫ v in (0:ℝ)..1, integrand d N (p+q) x v) = _
    rw [he]
    exact intervalIntegral.integral_add (integrand_int _ _ p _) (integrand_int _ _ q _)
  map_smul' c p := by
    ext x
    have he : integrand d N (c • p) x = c • integrand d N p x := by
      ext v
      simp [integrand,extPath,mul_left_comm]
    change (∫ v in (0:ℝ)..1, integrand d N (c • p) x v) = _
    rw [he]
    exact intervalIntegral.integral_smul c _

lemma mean_norm (hd : 0 < d) (hN : 0 < N) (p : Track) :
    ‖meanLinear d N p‖ ≤ ‖p‖/N := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [← weight_integral hd hN]
  apply intervalIntegral.norm_integral_le_of_norm_le (f := integrand d N p x) zero_le_one
    _ (((weight_cont d N).mul continuous_const).intervalIntegrable _ _)
  exact Eventually.of_forall fun v hv => by
    rw [integrand,norm_mul,Real.norm_of_nonneg (weight_pos _ _ hv.1)]
    exact mul_le_mul_of_nonneg_left (p.norm_coe_le_norm _) (weight_pos _ _ hv.1)

def mean (hd : 0 < d) (hN : 0 < N) : Track →L[ℝ] Track :=
  (meanLinear d N).mkContinuous (N:ℝ)⁻¹ (fun p => by
    rw [inv_mul_eq_div]
    exact mean_norm hd hN p)

lemma mean_eq (hd : 0 < d) (hN : 0 < N) (p : Track) (x : UnitTime) :
    mean hd hN p x = ∫ v in (0:ℝ)..1, integrand d N p x v := rfl

end Singular
end STLC3
