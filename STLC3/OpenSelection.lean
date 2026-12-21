/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParameterOrder
public import STLC3.FiniteTest

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set A} {x : A → E} {P : Data A E → Prop} {U : Set (Data A E)}

def FiniteAt (P : E → Prop) (b : E) := FiniteTest (fun z => P (z+b))

def curve (γ : A × ℝ → E) (n : ℕ) (z : A × ℝ) : Data A E := ((z.1,γ z),z.2^n)

def OpenSelection (s : Set A) (P : Data A E → Prop) (U : Set (Data A E)) :=
  ∃ (T : Set A) (n : ℕ) (γ : A × ℝ → E), T ⊆ s ∧ Large T ∧ 0 < n ∧
    ∀ p ∈ T, AnalyticAt ℝ γ (p,0) ∧ ((p,γ (p,0)),0) ∈ U ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 → P (curve γ n z)

lemma curve_analytic {γ : A × ℝ → E} {a : A}
    (h : AnalyticAt ℝ γ (a,0)) (n : ℕ) : AnalyticAt ℝ (curve γ n) (a,0) :=
  ((analytic_fst _).prod h).prod ((analytic_snd _).fun_pow _)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma curve_zero (γ : A × ℝ → E) {n : ℕ} (hn : 0 < n) (p : A) :
    curve γ n (p,0) = ((p,γ (p,0)),0) := by simp [curve,hn.ne']

variable [SecondCountableTopology A]

theorem Selection.upgrade {ι : Type*} [Finite ι] {f : ι → Data A E → ℝ}
    {σ : ι → SignType} {V : Set (Data A E)}
    (h : Selection s (fun z => ∀ i, SignType.sign (f i z) = σ i) V)
    (hv : ∀ z ∈ V, z ∈ U ∧ (∀ i, AnalyticAt ℝ (f i) z) ∧
      ∀ᶠ y in 𝓝 z, (∀ i, SignType.sign (f i y) = σ i) → P y) :
    OpenSelection s P U := by
  obtain ⟨T,n,γ,hT,hl,hn,hγ⟩ := h
  have h₀ (p : A) (hp : p ∈ T) := hv _ (hγ p hp).2.1
  have ha (p : A) (hp : p ∈ T) (i : ι) :
      AnalyticAt ℝ (f i ∘ curve γ n) (p,0) :=
    ((h₀ p hp).2.1 i).comp_of_eq (curve_analytic (hγ p hp).1 n) (curve_zero γ hn p)
  have hL := unit_form_all (g := fun i => f i ∘ curve γ n) hl ha
  refine ⟨_,n,γ,?_,hL,hn,?_⟩
  · exact fun _ hp => hT hp.1
  intro p hp
  refine ⟨(hγ p hp.1).1,(h₀ p hp.1).1,?_⟩
  have ht := (curve_analytic (hγ p hp.1).1 n).continuousAt.tendsto
  rw [curve_zero γ hn] at ht
  have he := eventually_all.mpr (fun i => (hp.2 i).stable
    (((hγ p hp.1).2.2.mono (fun _ ht => ht i)).frequently))
  filter_upwards [ht.eventually (h₀ p hp.1).2.2,he] with z hz he' hpos
  exact hz (fun i => he' i hpos)

variable [CompleteSpace A] [FiniteDimensional ℝ E]

/-- A single germ of finite analytic tests at a generic limit of
witnesses suffices for a selection on an open parameter neighbourhood. -/
theorem select_at {b : Data A E} {u : Ultrafilter (Data A E)}
    (hs : (u : Filter _) ≤ fibres s x) (hb : (u : Filter _) ≤ 𝓝 b)
    (hU : U ∈ 𝓝 b) (hP : FiniteAt P b) (he : ∀ᶠ z in u, P z) :
    OpenSelection s P U := by
  let v := u.map (fun z => z-b)
  have hv : (v : Filter (Data A E)) ≤ 𝓝 0 := by
    rw [Ultrafilter.coe_map]
    have ht : Tendsto (fun z => z-b) (𝓝 b) (𝓝 0) := by
      simpa using (show ContinuousAt (fun z => z-b) b by fun_prop).tendsto
    exact ht.mono_left hb
  have he' : ∀ᶠ z in v, P (z+b) := by
    rw [Ultrafilter.coe_map,eventually_map]
    simpa using he
  have hh := (hP v).holds (le_inf (Sturm.le_tests v) hv) he'
  obtain ⟨W,hw,V,hv',hWV⟩ := eventually_inf.mp hh
  obtain ⟨ι,hi,f,σ,hf,hu,ht⟩ := hw
  let g := fun i z => f i (z-b)
  have hg (i : ι) : AnalyticAt ℝ (g i) b :=
    (hf i).comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self b)
  have hg' := eventually_all.mpr (fun i => (hg i).eventually_analyticAt)
  have h₀ : ∀ᶠ z in 𝓝 b, (∀ i, SignType.sign (g i z) = σ i) → P z := by
    have ht' : Tendsto (fun z => z-b) (𝓝 b) (𝓝 0) := by
      simpa using (show ContinuousAt (fun z => z-b) b by fun_prop).tendsto
    filter_upwards [ht'.eventually (eventually_mem_set.mpr hv')] with z hz hσ
    simpa using hWV (z-b) ⟨ht _ hσ,hz⟩
  have h₁ := inter_mem hU (inter_mem hg' h₀.eventually_nhds)
  have h₂ := (selects A E).of_tests (P := fun z => ∀ i, SignType.sign (g i z) = σ i)
    hs hb h₁ (by
      have hx : ∀ᶠ z in Sturm.tests v, ∀ i, SignType.sign (f i z) = σ i :=
        ⟨ι,hi,f,σ,hf,hu,fun _ hz => hz⟩
      simpa only [g,add_sub_cancel_right] using hx)
  exact h₂.upgrade (fun _ hz => hz)

theorem select_open (hs : Large s)
    (h : ∀ p ∈ s, U ∈ 𝓝 ((p,x p),(0:ℝ)) ∧ FiniteAt P ((p,x p),0) ∧
      ∃ᶠ z in fibre p (x p), P z) :
    OpenSelection s P U := by
  obtain ⟨a,ha⟩ := hs.graph x
  obtain ⟨u,hu,hu',he⟩ := ha.ultra (fun p hp => (h p hp).2.2)
  exact select_at hu hu' (h a ha.mem).1 (h a ha.mem).2.1 he

end Param
end STLC3
