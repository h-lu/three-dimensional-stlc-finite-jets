/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)

def LocalError (θ : ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (-δ) δ,
    |D.crossingError W θ f y s| ≤ y^k

lemma across_analytic (B : Axis) : AnalyticAt ℝ (D.across W B) 0 :=
  (B.analyticAt _).comp (D.castBack_analytic W)

@[simp] lemma across_zero (B : Axis) : D.across W B 0 = 0 := by simp [across]

lemma across_power (h : D.Rises W B) (k : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (D.across W B s)^(k+1) ≤ s^k := by
  obtain ⟨C,hC,hb⟩ := linear_at_zero (D.across_analytic W B) (D.across_zero W B)
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,h.pos,self_mem_nhdsWithin,
    cost_power k (C^(k+1))] with s hb hy hs he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos hy] at hb
  rw [← mul_pow] at he
  exact (pow_le_pow_left₀ hy.le hb _).trans he

lemma difference_limit (hr : D.Rises W (ordinate F θ)) (hf : Puiseux f) :
    Tendsto (D.difference W θ f) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((F.Z.continuous.tendsto 0).comp (D.castBack_limit W)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [map_zero] at ht
  simpa only [difference,sub_zero,Function.comp_apply] using! ht.sub (hf.limit.comp hr.tends)

lemma difference_estimate (hr : D.Rises W (ordinate F θ)) (hf : Puiseux f)
    (S : Shape f) (he : D.LocalError W θ f (k+1)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), |D.difference W θ f s| ≤ s^k := by
  obtain ⟨δ,hδ,he⟩ := he
  let y := D.across W (ordinate F θ)
  let z := fun s => F.Z (D.castBack W s)
  let val := fun s (w : ℝ) => (((y s,w),deriv f (y s)),s)
  let J := D.pairing W θ
  obtain ⟨C,U,hU,hC⟩ := (D.pairing_analytic W θ).contDiffAt.exists_lipschitzOnWith
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((F.Z.continuous.tendsto 0).comp (D.castBack_limit W)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hv (w : ℝ → ℝ) (hw : Tendsto w (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun s => val s (w s)) (𝓝[>] 0) (𝓝 0) :=
    ((hr.small.prodMk_nhds hw).prodMk_nhds ((shape_limit S).comp hr.tends)).prodMk_nhds hi
  apply small_derivative (g := fun s => J (val s (z s))) C.coe_nonneg
    (by simp [difference,hf.zero]) (D.difference_limit W hr hf)
  filter_upwards [D.difference_deriv W θ hr (crossing_smooth hf),
    (hv z hz).eventually hU,(hv (f ∘ y) (hf.limit.comp hr.tends)).eventually hU,
    hr.tends.eventually he,Ioo_mem_nhdsGT hδ,D.across_power W hr k] with s hd hu hv he hs hp
  refine ⟨hd,?_⟩
  have hh := lipschitzOnWith_iff_norm_sub_le.mp hC hu hv
  have hm : ‖val s (z s)-val s (f (y s))‖ = |D.difference W θ f s| := by
    simp [val,difference,Prod.norm_def,Real.norm_eq_abs,y,z]
  change |J (val s (z s))| ≤ _
  change ‖J (val s (z s)) - J (val s (f (y s)))‖ ≤ _ at hh
  rw [Function.comp_apply,hm,Real.norm_eq_abs] at hh
  have ht : |J (val s (f (y s)))| ≤ s^k := (he s
    ⟨(neg_nonpos.mpr hδ.le).trans hs.1.le,hs.2.le⟩).trans hp
  have h₁ := abs_sub_le (J (val s (z s))) (J (val s (f (y s)))) 0
  rw [sub_zero,sub_zero] at h₁
  exact h₁.trans (add_le_add hh ht)

end Transit

end Cut
end System
end STLC3
