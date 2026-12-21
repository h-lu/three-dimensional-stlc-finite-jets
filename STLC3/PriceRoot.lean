/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OpenSelection

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {p : A} {f u : A × ℝ → ℝ} {k : ℕ}

def retime (v : A × ℝ → ℝ) (z : A × ℝ) := (z.1,z.2 * v z)

omit [CompleteSpace A] in
lemma retime_analytic {v : A × ℝ → ℝ} (h : AnalyticAt ℝ v (p,0)) :
    AnalyticAt ℝ (retime v) (p,0) :=
  (analytic_fst _).prod ((analytic_snd _).fun_mul h)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] in
@[simp] lemma retime_base (v : A × ℝ → ℝ) (p : A) : retime v (p,0) = (p,0) := by
  simp [retime]

/-- Solve v = h(p,s v) analytically, including the parameter dependence. -/
lemma speed {h : A × ℝ → ℝ} (ha : AnalyticAt ℝ h (p,0)) :
    ∃ v, AnalyticAt ℝ v (p,0) ∧ v (p,0) = h (p,0) ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), v z = h (retime v z) := by
  let c := h (p,0)
  let z := fun x : (A × ℝ) × ℝ => (x.1.1+p,x.1.2*(x.2+c))
  have hz : AnalyticAt ℝ z 0 :=
    (((analytic_fst _).comp (analytic_fst _)).fun_add analyticAt_const).prod
      (((analytic_snd _).comp (analytic_fst _)).fun_mul ((analytic_snd _).fun_add analyticAt_const))
  let H := fun x : (A × ℝ) × ℝ => x.2+c-h (z x)
  have hH : AnalyticAt ℝ H 0 := ((analytic_snd _).fun_add analyticAt_const).fun_sub
    (ha.comp_of_eq hz (by simp [z]))
  obtain ⟨w,hw,hw₀,he,_⟩ := implicit_id hH
    (Eventually.of_forall fun x => by simp [H,z,c])
  let R := fun y : A × ℝ => ((y.1-p,y.2),(0:ℝ))
  have hr : AnalyticAt ℝ R (p,0) :=
    (((analytic_fst _).fun_sub analyticAt_const).prod (analytic_snd _)).prod analyticAt_const
  have hr₀ : R (p,0) = 0 := by simp [R,Prod.zero_eq_mk]
  refine ⟨fun y => w (R y) + c,(hw.comp_of_eq hr hr₀).fun_add analyticAt_const,
    by simp [hr₀,hw₀,c],?_⟩
  have ht := hr.continuousAt.tendsto
  rw [hr₀] at ht
  filter_upwards [ht.eventually he] with y hy
  simpa [H,z,R,retime,sub_eq_zero] using hy

theorem normalize (hk : 0 < k) (hu : AnalyticAt ℝ u (p,0)) (hp : 0 < u (p,0))
    (he : ∀ᶠ z in 𝓝 (p,(0:ℝ)), f z = z.2^k * u z) :
    ∃ v, AnalyticAt ℝ v (p,0) ∧ 0 < v (p,0) ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), f (retime v z) = z.2^k := by
  obtain ⟨r,hr,hr₀,hr'⟩ := root_germ hk hp
  obtain ⟨v,hv,hv₀,hv'⟩ := speed ((hr.comp hu).fun_inv hr₀.ne')
  refine ⟨v,hv,hv₀.symm ▸ inv_pos.mpr hr₀,?_⟩
  have ht := (retime_analytic hv).continuousAt.tendsto
  rw [retime_base] at ht
  filter_upwards [hv',ht.eventually he,(hu.continuousAt.tendsto.comp ht).eventually hr',
    (hu.continuousAt.tendsto.comp ht).eventually_ne hp.ne'] with z hz he' hr'' hn
  change v z = (r (u (retime v z)))⁻¹ at hz
  change r (u (retime v z)) ^ k = u (retime v z) at hr''
  change u (retime v z) ≠ 0 at hn
  rw [he',show (retime v z).2 = z.2 * v z from rfl,mul_pow,mul_assoc,hz,inv_pow,hr'',
    inv_mul_cancel₀ hn,mul_one]

end Param
end STLC3
