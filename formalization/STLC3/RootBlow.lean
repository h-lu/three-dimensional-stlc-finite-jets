/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootDescent

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : Point A → ℝ} {a : A} {c : A → ℝ} {u : A → ℝ → ℝ}
    {s : Set A} {k : ℕ} {y : ℝ}

def blow (c : A → ℝ) (z : Point A) : Point A := (z.1,c z.1.1 + z.1.2*z.2)

def slopes (u : A → ℝ → ℝ) (p : A) := dslope (u p) 0

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
lemma blow_slopes (hc : c a = u a 0) (t : ℝ) :
    blow c ((a,t),slopes u a t) = ((a,t),u a t) := by
  have h : t * slopes u a t = u a t - u a 0 := by
    simpa [slopes] using sub_smul_dslope (u a) 0 t
  simp [blow,h,hc]

lemma analytic_blow (hc : AnalyticAt ℝ c a) :
    AnalyticAt ℝ (blow c) ((a,0),y) := by
  have h := analytic_fst ((a,(0:ℝ)),y)
  exact h.prod ((hc.comp_of_eq ((analytic_fst _).comp h) rfl).fun_add
    (((analytic_snd _).comp h).fun_mul (analytic_snd _)))

theorem blow_divide (hf : AnalyticAt ℝ f ((a,0),c a)) (hc : AnalyticAt ℝ c a)
    (hz : ∀ᶠ p in 𝓝 a, f ((p,0),c p) = 0) (y : ℝ) :
    ∃ g : Point A → ℝ, AnalyticAt ℝ g ((a,0),y) ∧
      ∀ᶠ z in 𝓝 ((a,(0:ℝ)),y), f (blow c z) = z.1.2 * g z ∧ dy f (blow c z) = dy g z := by
  have hb := analytic_blow (y := y) hc
  have hb₀ : blow c ((a,0),y) = ((a,0),c a) := by simp [blow]
  have hf' : AnalyticAt ℝ f (blow c ((a,0),y)) := by rwa [hb₀]
  obtain ⟨g,hg,he⟩ := time_divide (hf'.comp hb) (by
    filter_upwards [(continuousAt_fst (p := (a,y))).tendsto.eventually hz] with p hp
    simpa [blow] using hp)
  let U := {z : Point A | 0 < z.1.2}
  have hu : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
  have hcl : ((a,(0:ℝ)),y) ∈ closure U := by
    have ht : Tendsto (fun t : ℝ => ((a,t),y)) (𝓝[>] 0) (𝓝 ((a,0),y)) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) tendsto_id)).prodMk_nhds tendsto_const_nhds
    exact mem_closure_of_tendsto ht self_mem_nhdsWithin
  have hd : dy f ∘ blow c =ᶠ[𝓝 ((a,0),y)] dy g := by
    apply analytic_identity ((analytic_dy hf').comp hb) (analytic_dy hg) hu hcl
    filter_upwards [he,hb.continuousAt.tendsto.eventually hf'.eventually_analyticAt,
      (hf'.comp hb).eventually_analyticAt] with z he' ha ha' hpos
    have hh := (dy_spec ha).comp (h := fun t => c z.1.1 + z.1.2*t) z.2
      (((hasDerivAt_id' z.2).const_mul z.1.2).const_add (c z.1.1))
    have hh' := (dy_spec ha').unique hh
    rw [mul_one,mul_comm,he'.2] at hh'
    exact (mul_left_cancel₀ (show 0 < z.1.2 from hpos).ne' hh').symm
  exact ⟨g,hg,(he.and hd).mono (fun _ h => ⟨h.1.1,h.2⟩)⟩

theorem RootData.blowup (h : RootData (k+1) f u a) (hc : c a = u a 0)
    (hg : AnalyticAt ℝ g ((a,0),slopes u a 0))
    (he : ∀ᶠ z in 𝓝 ((a,(0:ℝ)),slopes u a 0),
      f (blow c z) = z.1.2*g z ∧ dy f (blow c z) = dy g z) :
    RootData (k+1) g (slopes u) a ∧ ∀ᶠ y in 𝓝 (slopes u a 0), g ((a,0),y) = 0 := by
  have ha : AnalyticAt ℝ (slopes u a) 0 := h.branch.dslope _
  have hal : AnalyticAt ℝ (fun t => ((a,t),slopes u a t)) 0 :=
    (analyticAt_const.prod analyticAt_id).prod ha
  have he' := hal.continuousAt.tendsto.eventually he
  have hz : ∀ᶠ t in 𝓝 (0:ℝ), g ((a,t),slopes u a t) = 0 := by
    apply analytic_identity (hg.comp (f := fun t => ((a,t),slopes u a t)) (x := 0) hal)
      (analyticAt_const (v := (0:ℝ))) isOpen_Ioi (by rw [closure_Ioi]; exact le_rfl)
    filter_upwards [h.eq,he'] with t ht ht' hp
    rw [blow_slopes hc] at ht'
    exact (mul_eq_zero.mp (ht'.1.symm.trans ht)).resolve_left (show 0 < t from hp).ne'
  refine ⟨⟨ha,hg,hz,?_⟩,?_⟩
  · obtain ⟨v,hv,hl⟩ := h.order
    refine ⟨v,hv,hl.congr ?_⟩
    filter_upwards [he'] with t ht
    rw [blow_slopes hc] at ht
    exact ht.2
  · let w := slopes u a 0
    have hb : AnalyticAt ℝ (fun r => ((a,(0:ℝ)),w+r)) 0 :=
      analyticAt_const.prod (analyticAt_const.fun_add analyticAt_id)
    have h₀ : ((a,(0:ℝ)),w+0) = ((a,0),slopes u a 0) := by simp [w]
    have h₁ := hg.comp_of_eq hb h₀
    have hh : ∀ᶠ r in 𝓝 (0:ℝ), g ((a,0),w+r) = 0 := by
      refine Division.homogeneous (A := fun _ => 0) h₁ analyticAt_const
        (by simpa [w] using hz.self_of_nhds) ?_
      have ht := hb.continuousAt.tendsto
      rw [h₀] at ht
      filter_upwards [ht.eventually he,shifted_dy hg] with r hr hd
      rw [hd,← hr.2]
      simpa [blow,hc] using h.singular
    have ht : Tendsto (fun t => t-w) (𝓝 w) (𝓝 (0:ℝ)) := by
      simpa using (show ContinuousAt (fun t => t-w) w by fun_prop).tendsto
    simpa [w] using ht.eventually hh

end Param
end STLC3
