/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameExtrema
public import STLC3.PuiseuxHeight
public import Mathlib.Order.Filter.Curry

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

namespace Radius

variable {K : Base l}

/-- The radius may shrink separately on each parameter fibre. -/
abbrev near (l : Filter α) := l.curry (𝓝[>] (0:ℝ))

lemma fst (l : Filter α) : Tendsto Prod.fst (near l) l :=
  tendsto_fst.mono_left curry_le_prod

lemma snd (l : Filter α) : Tendsto Prod.snd (near l) (𝓝[>] (0:ℝ)) :=
  tendsto_snd.mono_left curry_le_prod

lemma proper (K : Base l) : NeBot (near l) := by
  let := K.proper
  refine ⟨fun he => ?_⟩
  have hh : ∀ᶠ _ in near l, False := by rw [he]; simp
  obtain ⟨x,hx⟩ := (eventually_curry_iff.mp hh).exists
  exact hx.exists.choose_spec

def lifted (K : Base l) : Base (near l) :=
  let := proper K
  K.pull (fst l)

lemma lift {a : α → ℝ} (ha : K.known a) :
    (lifted K).known (fun z => a z.1) := ⟨a,ha,EventuallyEq.rfl⟩

lemma scalar {b : α × ℝ → ℝ} (hb : (lifted K).known b) :
    ∃ a, K.known a ∧ ∀ᶠ z in near l, b z = a z.1 := by
  obtain ⟨a,ha,he⟩ := hb
  exact ⟨a,ha,he.symm⟩

lemma tuple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b : α × ℝ → E} {r : E} (hb : (lifted K).Tuple b) (ht : Tendsto b (near l) (𝓝 r)) :
    ∃ a, K.Tuple a ∧ Tendsto a l (𝓝 r) ∧ ∀ᶠ z in near l, b z = a z.1 := by
  let := proper K
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨a,ha,ht',he⟩ := Base.Along.pi (K := K) (fst l)
    (b := e ∘ b) (fun i => hb ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))
    ((e.continuous.tendsto _).comp ht)
  refine ⟨_,(K.pi ha).linear e.symm.toContinuousLinearMap,?_,?_⟩
  · simpa [Function.comp_def] using (e.symm.continuous.tendsto _).comp ht'
  filter_upwards [he] with z hz
  change a z.1 = e (b z) at hz
  simp [hz]

lemma fixed_scale (K : Base l) : NewScale (lifted K) (Prod.snd : α × ℝ → ℝ) := by
  refine ⟨(snd l).eventually eventually_mem_nhdsWithin,?_⟩
  rintro b ⟨_,a,ha,_,he⟩
  obtain ⟨c,hc,he'⟩ := scalar ha
  left
  have ht : Tendsto (fun z : α × ℝ => c z.1 * z.2) (near l) (𝓝 0) := by
    apply Tendsto.curry (f := fun x r => c x * r)
    apply Eventually.of_forall
    intro x
    simpa only [mul_zero,id_eq] using
      (tendsto_const_nhds (x := c x)).mul (tendsto_id'.mpr nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  exact ht.congr' ((he.and he').mono fun _ hx => by simp [hx.1,hx.2])

def field (K : Base l) : Base (near l) := Scale.Normal.extension (fixed_scale K).normal

lemma radius (K : Base l) : (field K).known Prod.snd :=
  (Term.weight (Weight.self _ (fixed_scale K).1)).factor (fixed_scale K)

lemma param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : α → E} (ha : K.Tuple a) :
    (field K).Tuple (fun z => a z.1) :=
  fun L => (fixed_scale K).factor_base (lift (ha L))

end Radius
end Tame
end STLC3
