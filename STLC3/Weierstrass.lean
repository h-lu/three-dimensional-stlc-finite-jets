/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticRemainder
public import STLC3.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Companion
variable {n d : ℕ} {r : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {f : E × ℝ → ℝ}

def rescale (d : ℕ) (r : ℝ) : Coeff d →L[ℝ] Coeff d :=
  ContinuousLinearMap.pi (fun i : Fin d =>
    (r^d / r^i.val) • (ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ))

lemma poly_rescale (hr : r ≠ 0) (c : Coeff d) (y : ℝ) :
    poly (rescale d r c) y = r^d * poly c (y/r) := by
  unfold poly
  rw [ev_apply,ev_apply,mul_add,div_pow,mul_div_cancel₀ _ (pow_ne_zero d hr),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change y^i.val * (r^d / r^i.val * c i) = _
  rw [div_pow]
  ring

lemma solve_remainder {R : E × Coeff d → Coeff d}
    (hr : r ≠ 0) (hR : AnalyticAt ℝ R 0) (h₀ : ∀ c, R (0,c) = r^d • (-c)) :
    ∃ g : E → Coeff d, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ ∀ᶠ x in 𝓝 0, R (x,g x) = 0 := by
  let b := -(r^d)
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hr)
  have hs : AnalyticAt ℝ (fun z => b⁻¹ • R z) 0 :=
    (analyticAt_const (v := b⁻¹)).fun_smul hR
  have hi : ∀ c, b⁻¹ • R (0,c) = c := by
    intro c
    rw [h₀,smul_neg,← neg_smul]
    exact inv_smul_smul₀ hb c
  obtain ⟨G,hG,hG₀,hG',_⟩ := implicit_id hs (Eventually.of_forall hi)
  have hg : AnalyticAt ℝ (fun x : E => G (x,0)) 0 :=
    hG.comp (f := fun x => (x,0)) (x := (0:E)) (analyticAt_id.prod analyticAt_const)
  refine ⟨_,hg,hG₀,?_⟩
  have ht : Tendsto (fun x : E => (x,(0:Coeff d))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hG'] with x hx
  exact (smul_eq_zero.mp hx).resolve_left (inv_ne_zero hb)

theorem prepare_normalized (hf : AnalyticAt ℝ f 0)
    (h : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = y^(n+1)) :
    ∃ (c : E → Coeff (n+1)) (U : E × ℝ → ℝ),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ AnalyticAt ℝ U 0 ∧ U 0 = 1 ∧
      ∀ᶠ z in 𝓝 (0 : E × ℝ), f z = U z * poly (c z.1) z.2 := by
  obtain ⟨r,V,R,hr,hV,hR,hV₀,hR₀,hdiv⟩ := remainder hf h
  obtain ⟨g,hg,hg₀,he⟩ := solve_remainder hr.ne' hR hR₀
  let Z := fun z : E × ℝ => (z.1,g z.1,z.2/r)
  have hZ : AnalyticAt ℝ Z 0 := (analytic_fst _).prod
    ((hg.comp (f := Prod.fst) (x := (0:E × ℝ)) (analytic_fst _)).prod
      ((analytic_snd _).fun_div analyticAt_const hr.ne'))
  have hZ₀ : Z 0 = 0 := by simp [Z,hg₀]
  have hV' := (show AnalyticAt ℝ V (Z 0) by rwa [hZ₀]).comp hZ
  let c := fun x => rescale (n+1) r (g x)
  let U := fun z => V (Z z) / r^(n+1)
  have hU : AnalyticAt ℝ U 0 := hV'.fun_div analyticAt_const (pow_ne_zero _ hr.ne')
  refine ⟨c,U,((rescale _ r).analyticAt _).comp hg,by simp [c,hg₀],hU,?_,?_⟩
  · unfold U
    rw [hZ₀,hV₀,div_self (pow_ne_zero _ hr.ne')]
  have ht := hZ.continuousAt.tendsto
  rw [hZ₀] at ht
  filter_upwards [ht.eventually hdiv,
    (continuousAt_fst (p := (0:E × ℝ))).tendsto.eventually he] with z hz he'
  change f (z.1,r*(z.2/r)) = V (Z z) * poly (g z.1) (z.2/r) +
    ev _ (R (z.1,g z.1)) at hz
  rw [mul_div_cancel₀ _ hr.ne',Prod.mk.eta,he',map_zero,add_zero] at hz
  unfold U c
  rw [poly_rescale hr.ne',← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  exact hz


/-- Real analytic Weierstrass preparation at the origin. The hypotheses
specify the order and first coefficient of the restriction to the last
axis. The coefficient space is ordered by increasing monomial degree. -/
theorem prepare {v : ℝ} (hf : AnalyticAt ℝ f 0) (hv : v ≠ 0)
    (h : Leading d (fun y => f (0,y)) v) :
    ∃ (c : E → Coeff d) (U : E × ℝ → ℝ),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ AnalyticAt ℝ U 0 ∧ U 0 = v ∧
      ∀ᶠ z in 𝓝 (0 : E × ℝ), f z = U z * poly (c z.1) z.2 := by
  obtain ⟨g,hg,hg₀,he⟩ := h
  cases d with
  | zero =>
    have h₀ : f 0 = v := by
      change f (0,0) = v
      simpa only [pow_zero,one_smul,hg₀] using he.self_of_nhds
    refine ⟨fun _ => 0,f,analyticAt_const,rfl,hf,h₀,Eventually.of_forall ?_⟩
    intro z
    simp [poly,ev_apply]
  | succ n =>
    let G := fun z : E × ℝ => g z.2
    have hG : AnalyticAt ℝ G 0 :=
      hg.comp (f := Prod.snd) (x := (0:E × ℝ)) (analytic_snd _)
    have hG₀ : G 0 ≠ 0 := hg₀.trans_ne hv
    have hs : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y)/G (0,y) = y^(n+1) := by
      filter_upwards [he,hg.continuousAt.eventually_ne (hg₀.trans_ne hv)] with y hy hne
      rw [hy,smul_eq_mul]
      exact mul_div_cancel_right₀ _ hne
    obtain ⟨c,U,hc,hc₀,hU,hU₀,hu⟩ := prepare_normalized (hf.fun_div hG hG₀) hs
    refine ⟨c,fun z => G z * U z,hc,hc₀,hG.fun_mul hU,by simp only [hU₀,mul_one]; exact hg₀,?_⟩
    filter_upwards [hu,hG.continuousAt.eventually_ne hG₀] with z hz hn
    rw [mul_assoc,← hz,mul_div_cancel₀ _ hn]

theorem weierstrass (hf : AnalyticAt ℝ f 0) (h : ¬∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = 0) :
    ∃ (d : ℕ) (c : E → Coeff d) (U : E × ℝ → ℝ),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ AnalyticAt ℝ U 0 ∧ U 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : E × ℝ), f z = U z * poly (c z.1) z.2 := by
  have hi : AnalyticAt ℝ (fun y => f (0,y)) 0 :=
    hf.comp (x := (0:ℝ)) (f := fun y => (0,y)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨d,v,hv,h₁⟩ := Leading.exists_of_nonzero hi h
  obtain ⟨c,U,hc,hc₀,hU,hU₀,he⟩ := prepare hf hv h₁
  exact ⟨d,c,U,hc,hc₀,hU,hU₀.trans_ne hv,he⟩

end Companion
end STLC3
