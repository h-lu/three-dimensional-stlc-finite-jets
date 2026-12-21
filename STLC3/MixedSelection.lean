/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OpenSelection
public import STLC3.BoundedModel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame
namespace Param
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ E]
    {s : Set A} {x : A → E} {P R : Data A E → Prop}

omit [FiniteDimensional ℝ E] in
lemma sign_rel {f : E → ℝ} (hf : Func f) (b : SignType) :
    Rel (fun z => SignType.sign (f z) = b) := by
  cases b with
  | zero => exact (hf.eq (Func.const 0)).congr fun _ => sign_eq_zero_iff.symm
  | neg => exact (hf.lt (Func.const 0)).congr fun _ => sign_eq_neg_one_iff.symm
  | pos => exact ((Func.const 0).lt hf).congr fun _ => sign_eq_one_iff.symm

lemma local_rel {b : E} {U : Set E} (h : U ∈ 𝓝 b) :
    ∃ V ∈ 𝓝 b, Rel (fun z => z ∈ V) ∧ V ⊆ U := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have ht := e.symm.continuous.tendsto (e b)
  rw [e.symm_apply_apply] at ht
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (ht h)
  exact ⟨e ⁻¹' ball (e b) r,e.continuous.continuousAt (ball_mem_nhds _ hr),
    (Rel.ball _ _).comp (Func.linear e.toContinuousLinearMap),
    fun z hz => by simpa using (show e.symm (e z) ∈ U from he hz)⟩

/-- Even if the original formula is only described at the selected
limit point, one sign pattern gives a global subrelation. -/
theorem FiniteAt.local {b : E} {P : E → Prop} {u : Ultrafilter E} (hP : FiniteAt P b)
    (hb : (u : Filter E) ≤ 𝓝 b) (he : ∀ᶠ z in u, P z) {U : Set E} (hU : U ∈ 𝓝 b) :
    ∃ W, Rel W ∧ (∀ z, W z → z ∈ U ∧ P z) ∧ ∀ᶠ z in u, W z := by
  let v := u.map (fun z => z-b)
  have ht' : Tendsto (fun z => z-b) (𝓝 b) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z => z-b) b by fun_prop).tendsto
  have hv : (v : Filter E) ≤ 𝓝 0 := ht'.mono_left hb
  have he' : ∀ᶠ z in v, P (z+b) := by
    rw [Ultrafilter.coe_map,eventually_map]
    simpa using he
  have hh := (hP v).holds (le_inf (Sturm.le_tests v) hv) he'
  obtain ⟨W,hw,V,hv',hWV⟩ := eventually_inf.mp hh
  obtain ⟨ι,hi,f,σ,hf,hu,ht⟩ := hw
  let g := fun i z => f i (z-b)
  have hg (i : ι) : AnalyticAt ℝ (g i) b :=
    (hf i).comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self b)
  choose G hG hG' using fun i => analytic_germ (hg i)
  have h₀ : ∀ᶠ z in 𝓝 b, (∀ i, SignType.sign (G i z) = σ i) → P z := by
    filter_upwards [ht'.eventually (eventually_mem_set.mpr hv'),eventually_all.mpr hG']
      with z hz hz' hσ
    have hx : ∀ i, SignType.sign (f i (z-b)) = σ i :=
      fun i => (congrArg SignType.sign (hz' i)).trans (hσ i)
    simpa using hWV (z-b) ⟨ht _ hx,hz⟩
  obtain ⟨T,hT,hrel,hsub⟩ := local_rel (inter_mem hU h₀)
  refine ⟨_,hrel.and (Rel.all (fun i => sign_rel (hG i) (σ i))),
    fun _ hz => ⟨(hsub hz.1).1,(hsub hz.1).2 hz.2⟩,?_⟩
  have hx : ∀ᶠ z in Sturm.tests v, ∀ i, SignType.sign (f i z) = σ i :=
    ⟨ι,hi,f,σ,hf,hu,fun _ hz => hz⟩
  have hh' : ∀ᶠ z in u, ∀ i, SignType.sign (g i z) = σ i :=
    hx.filter_mono (Sturm.le_tests v)
  filter_upwards [hb hT,hh',hb (eventually_all.mpr hG')] with z hz hs he
  exact ⟨hz,fun i => (congrArg SignType.sign (he i).symm).trans (hs i)⟩


theorem tame_select_open (hr : Rel R) {C : ℝ} (hb : ∀ z, R z → ‖z.1.2‖ ≤ C)
    (hs : ∃ᶠ z in fibres s x, R z) : OpenSelection s R univ := by
  have ht : ∃ᶠ a in residual A, a ∈ s ∧ ∃ᶠ z in fibre a (x a), R z :=
    fibres_iff.mp hs
  obtain ⟨u,hu,he⟩ := Sturm.ultra ht
  let K := OpenParam.generic hu
  have hk := OpenParam.regular hu
  let W := fun z : (A × ℝ) × E => R ((z.1.1,z.2),z.1.2)
  have hW : Rel W := by
    have hv := Func.fst (E := A × ℝ) (F := E)
    exact hr.comp (((Func.fst.comp hv).prod Func.snd).prod (Func.snd.comp hv))
  have hn : ∃ᶠ z in Radius.near (OpenParam.around u), ∃ y, W (z,y) := by
    apply (frequently_curry_iff _).mpr
    apply Frequently.filter_mono _ (OpenParam.le u)
    apply he.frequently.mono
    intro a ha
    have hx := frequently_map.mp ha.2
    apply tendsto_snd.frequently
    exact hx.mono fun z hz => ⟨z.1,hz⟩
  have hparam : (Radius.field K).Tuple id :=
    (Radius.param hk.point).prod ((Radius.field K).tuple_scalar (Radius.radius K))
  obtain ⟨y,hy,hy'⟩ := hW.select hparam hn
  have hm := Radius.bounded_model hy (hy'.mono fun _ hz => hb _ hz)
  obtain ⟨d,γ,hd,hγ⟩ := hm.joint hk hW hy'
  let T := {a ∈ s | AnalyticAt ℝ γ (a,0) ∧
    ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 → R (curve γ d z)}
  have hT : ∀ᶠ a in u, a ∈ T :=
    (he.and (hγ.filter_mono (OpenParam.le u))).mono fun _ ha => ⟨ha.1.1,ha.2⟩
  have hl : Large T := (hT.frequently.filter_mono hu)
  exact ⟨T,d,γ,fun _ ha => ha.1,hl,hd,fun _ ha => ⟨ha.2.1,mem_univ _,ha.2.2⟩⟩

/-- Parametric selection retaining additional quantified conditions.
No regularity of the map of limiting witnesses is needed. -/
theorem mixed_select_open (hs : Large s) (hr : Rel R)
    (h : ∀ p ∈ s, FiniteAt P ((p,x p),0) ∧
      ∃ᶠ z in fibre p (x p), P z ∧ R z) :
    OpenSelection s (fun z => P z ∧ R z) univ := by
  obtain ⟨a,ha⟩ := hs.graph x
  obtain ⟨u,hu,hu',he⟩ := ha.ultra (fun p hp => (h p hp).2)
  let C := ‖x a‖+1
  have hb : ∀ᶠ z : Data A E in 𝓝 ((a,x a),(0:ℝ)), ‖z.1.2‖ ≤ C :=
    (show ContinuousAt (fun z : Data A E => ‖z.1.2‖) ((a,x a),(0:ℝ)) by fun_prop).eventually
      (ge_mem_nhds (lt_add_one _))
  obtain ⟨W,hW,hW',hw⟩ := (h a ha.mem).1.local hu' (he.mono fun _ hz => hz.1) hb
  have hr' := hW.and hr
  have hl := tame_select_open hr' (C := C) (fun _ hz => (hW' _ hz.1).1)
    ((hw.and (he.mono fun _ hz => hz.2)).frequently.filter_mono hu)
  obtain ⟨T,d,γ,hT,hl',hd,hγ⟩ := hl
  refine ⟨T,d,γ,hT,hl',hd,fun p hp => ⟨(hγ p hp).1,mem_univ _,?_⟩⟩
  filter_upwards [(hγ p hp).2.2] with z hz hpos
  exact ⟨(hW' _ (hz hpos).1).2,(hz hpos).2⟩

end Param
end STLC3
