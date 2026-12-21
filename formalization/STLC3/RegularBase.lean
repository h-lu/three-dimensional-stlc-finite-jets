/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OpenBase

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {l : Filter E} {K : Base l}

/-- On a regular base, large sets contain large open sets and
coefficients are analytic on such a set. -/
structure Regular (K : Base l) : Prop where
  point : K.Tuple id
  localize : ∀ ⦃P : E → Prop⦄, (∀ᶠ x in l, P x) → ∀ᶠ x in l, ∀ᶠ y in 𝓝 x, P y
  scalar : ∀ ⦃f⦄, K.known f → ∀ᶠ x in l, AnalyticAt ℝ f x

lemma Regular.analytic [FiniteDimensional ℝ F] (h : Regular K) {p : E → F}
    (hp : K.Tuple p) : ∀ᶠ x in l, AnalyticAt ℝ p x := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have ht (i) := h.scalar (hp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))
  filter_upwards [eventually_all.mpr ht] with x hx
  have he : AnalyticAt ℝ (fun x => e (p x)) x := AnalyticAt.pi (f := fun i x => e (p x) i) hx
  simpa [Function.comp_def] using (e.symm.toContinuousLinearMap.analyticAt _).comp he

lemma OpenParam.regular [FiniteDimensional ℝ E] {u : Ultrafilter E}
    (hu : (u : Filter E) ≤ residual E) : Regular (generic hu) where
  point := fun L => Eventually.of_forall fun _ => L.analyticAt _
  localize _ h := (eventually_bind.mp h).mono fun _ hx => hx.eventually_nhds
  scalar f h := by
    change ∀ᶠ x in u, AnalyticAt ℝ f x at h
    exact eventually_bind.mpr (h.mono fun _ hx => hx.eventually_analyticAt)

def Tail (P : F × ℝ → Prop) (z : F × ℝ) :=
  0 < z.2 ∧ ∀ r : ℝ, 0 < r → r < z.2 → P (z.1,r)

lemma Rel.tail {P : F × ℝ → Prop} (h : Rel P) : Rel (Tail P) := by
  have x := (Func.fst (E := F) (F := ℝ)).comp (Func.fst (F := ℝ))
  have y := (Func.snd (E := F) (F := ℝ)).comp (Func.fst (F := ℝ))
  have r := Func.snd (E := F × ℝ) (F := ℝ)
  exact ((Func.const 0).lt Func.snd).and (((Func.const 0).lt r).imp
    ((r.lt y).imp (h.comp (x.prod r)))).univ

lemma track {α : Type} {l : Filter α} {K : Base l} {x : α → F} {P : F × ℝ → Prop}
    (hp : Rel P) (hx : K.Tuple x) (hh : ∀ᶠ a in l, ∀ᶠ s in 𝓝[>] (0:ℝ), P (x a,s)) :
    ∃ δ, K.known δ ∧ ∀ᶠ a in l, Tail P (x a,δ a) := by
  let := K.proper
  obtain ⟨δ,hδ,he⟩ := hp.tail.select hx (hh.frequently.mono fun a ha => by
    obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
    exact ⟨d,hd,fun _ h₁ h₂ => hd' ⟨h₁,h₂⟩⟩)
  exact ⟨δ,hδ.scalar,he⟩

lemma Regular.joint (h : Regular K) {x : E → F} {P : F × ℝ → Prop}
    (hp : Rel P) (hx : K.Tuple x) (hh : ∀ᶠ a in l, ∀ᶠ s in 𝓝[>] (0:ℝ), P (x a,s)) :
    ∀ᶠ a in l, ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 → P (x z.1,z.2) := by
  obtain ⟨δ,hδ,he⟩ := track hp hx hh
  filter_upwards [h.localize he,h.scalar hδ] with a ha ht
  have hk : Tendsto (fun z : E × ℝ => δ z.1) (𝓝 (a,0)) (𝓝 (δ a)) :=
    ht.continuousAt.tendsto.comp (continuous_fst.tendsto _)
  have hs : Tendsto Prod.snd (𝓝 (a,(0:ℝ))) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [(continuous_fst.tendsto (a,(0:ℝ))).eventually ha,
    hs.eventually_lt hk ha.self_of_nhds.1] with z hz hh hp
  exact hz.2 z.2 hp hh

end Tame
end STLC3
