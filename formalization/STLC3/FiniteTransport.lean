/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RelativeAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι γ : Type} {u : Ultrafilter α} {b : ι → α → ℝ} {g : α → ℝ}
    {l : Filter γ} {K : Base l} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : γ → V} {f h : γ → ℝ}

/-- The selection of test functions precedes the perturbation and
its domain and number of variables. -/
def Transport (u : Ultrafilter α) (b : ι → α → ℝ) (g : α → ℝ) (s : Finset ι) :=
  ∀ {γ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter γ} {K : Base l} {z : γ → V} {x y : γ → α},
    Tendsto x l (u : Filter α) → (∀ c : α → ℝ, K.known (c ∘ x)) → Tendsto z l (𝓝 0) →
    (∀ i ∈ s, Relative K z (b i ∘ x) (b i ∘ y)) → Relative K z (g ∘ x) (g ∘ y)

lemma transport (h : Factored (center u b) (delta b) (fun p => g p.2)) :
    ∃ s, Transport u b g s := by
  classical
  obtain ⟨m,w,⟨m₀,_,hm⟩,⟨_,s,hδ,P,_,_,_,p,a,F,hp,ht,hF,he⟩,hw,hg⟩ := h
  obtain ⟨q,hq,hp'⟩ := pull_tuple (first u b) hp ht
  have h₁ : F (a,0) = 1 := tendsto_nhds_unique
    ((hF.continuousAt.tendsto.comp (ht.prodMk_nhds hδ)).congr' (EventuallyEq.symm he)) hw
  have hd : ∀ᶠ v in changes u b,
      g v.2 = m₀ v.1 * F (q v.1,coords (delta b) s v) := by
    filter_upwards [hm,he,hp',hg] with v hm he hp hg
    change m₀ v.1 = m v at hm
    rw [hg,he,hm,hp]
  have h₀ : ∀ᶠ v in u, g v = m₀ v * F (q v,0) := by
    filter_upwards [(diagonal u b).eventually hd] with v hv
    have : coords (delta b) s (v,v) = 0 := by ext i; simp [coords,delta]
    rwa [this] at hv
  obtain ⟨t,r,hr,htr⟩ := hd
  refine ⟨s ∪ t,?_⟩
  intro γ V _ _ l K z x y hx hc hz h
  let D := fun a => coords (delta b) s (x a,y a)
  have hD : ∀ i : ↥s, Form K z (fun a => D a i) ∧ Tendsto (fun a => D a i) l (𝓝 0) :=
    fun i => (h _ (Finset.mem_union_left t i.property)).change (hc _)
  have htD : Tendsto D l (𝓝 0) := tendsto_pi_nhds.mpr fun i => (hD i).2
  have hfD : Form K z D := Form.pi hz fun i => (hD i).1
  have hk : K.Tuple (q ∘ x) := fun L => hc (L ∘ q)
  have htq := hq.comp hx
  let W₀ := fun a => F (q (x a),0)
  let W := fun a => F (q (x a),D a)
  have hW₀ : Tendsto W₀ l (𝓝 1) := by
    rw [← h₁]
    exact hF.continuousAt.tendsto.comp (htq.prodMk_nhds tendsto_const_nhds)
  have hW : Tendsto W l (𝓝 1) := by
    rw [← h₁]
    exact hF.continuousAt.tendsto.comp (htq.prodMk_nhds htD)
  have hform : Form K z W := ((Form.param hz hk htq).prod hfD).bind
    (htq.prodMk_nhds htD) hF
  refine ⟨_,hform.mul (Form.scalar hz (hc (fun v => (F (q v,0))⁻¹))
    (hW₀.inv₀ one_ne_zero)),by simpa using hW.mul (hW₀.inv₀ one_ne_zero),?_⟩
  have hclose : ∀ᶠ a in l, ∀ i : ↥t, Close r (b i.val (x a)) (b i.val (y a)) :=
    eventually_all.mpr fun i => (h _ (Finset.mem_union_right s i.property)).close hr
  filter_upwards [hx.eventually htr,hx.eventually h₀,hclose,hW₀.eventually_ne one_ne_zero]
    with a ha ha₀ hca hne
  have hae : g (y a) = m₀ (x a) * W a := ha (y a) fun i hi => hca ⟨i,hi⟩
  change g (x a) = m₀ (x a) * W₀ a at ha₀
  change g (y a) = g (x a) * (W a * (W₀ a)⁻¹)
  rw [hae,ha₀]
  field_simp

theorem Last.transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Ultrafilter (E × ℝ)) {G : E × ℝ → ℝ} (h : Func G) :
    ∃ s, Transport U read G s :=
  Preparation.transport (factor U h)

end Tame.Preparation
end STLC3
