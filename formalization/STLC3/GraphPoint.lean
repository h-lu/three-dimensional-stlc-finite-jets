/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParamGerm

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open TopologicalSpace

variable {A B H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set A} {a : A} {x : A → B}

abbrev GraphPoint (s : Set A) (x : A → B) (a : A) :=
  Generic s (fun p => (p,x p)) a

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma Large.graph [SecondCountableTopology A] [SecondCountableTopology B]
    (h : Large s) (x : A → B) : ∃ a, GraphPoint s x a :=
  h.generic (fun p => (p,x p))

namespace GraphPoint

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma retain (ha : GraphPoint s x a) {P : A × B → Prop}
    (hp : ∀ᶠ z in 𝓝 (a,x a), P z) : Large {p ∈ s | P (p,x p)} :=
  ha.large {z | P z} hp

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma near (ha : GraphPoint s x a) {P : A → Prop}
    (hp : ∀ᶠ p in 𝓝 a, P p) : Large {p ∈ s | P p} :=
  ha.retain ((continuousAt_fst (p := (a,x a))).tendsto.eventually hp)

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma dense_base (ha : GraphPoint s x a) : closure s ∈ 𝓝 a :=
  mem_of_superset (ha.dense univ univ_mem) (closure_mono inter_subset_left)

/-- The zero germ on each of the chosen fibres forces the joint
analytic germ to be zero at a generic graph point. -/
theorem zero [CompleteSpace H] {g : A × B → H} (ha : GraphPoint s x a)
    (hg : AnalyticAt ℝ g (a,x a))
    (he : ∀ p ∈ s, ∀ᶠ y in 𝓝 (x p), g (p,y) = 0) :
    ∀ᶠ z in 𝓝 (a,x a), g z = 0 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  rw [← ball_prod_same] at h
  let S := s ∩ (fun p => (p,x p)) ⁻¹' (ball a r ×ˢ ball (x a) r)
  have hs : closure S ∈ 𝓝 a := ha.dense _ (by rw [ball_prod_same]; exact ball_mem_nhds _ hr)
  have hz (p : A) (hp : p ∈ S) (y : B) (hy : y ∈ ball (x a) r) : g (p,y) = 0 := by
    have hf : AnalyticOnNhd ℝ (fun z => g (p,z)) (ball (x a) r) :=
      fun z hz => (h (p,z) ⟨hp.2.1,hz⟩).comp (f := fun z => (p,z)) (x := z)
        (analyticAt_const.prod analyticAt_id)
    exact hf.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected hp.2.2 (he p hp.1) hy
  have hb : ball a r ×ˢ ball (x a) r ∈ 𝓝 (a,x a) := by
    rw [ball_prod_same]
    exact ball_mem_nhds _ hr
  filter_upwards [hb,(continuousAt_fst (p := (a,x a))).tendsto.eventually
    (eventually_mem_set.mpr hs)] with z hz₁ hz₂
  by_contra hn
  have hf : ContinuousAt (fun p => g (p,z.2)) z.1 :=
    (h z hz₁).continuousAt.comp (f := fun p => (p,z.2)) (by fun_prop)
  obtain ⟨p,hp,hne⟩ := (mem_closure_iff_frequently.mp hz₂ |>.and_eventually
    (hf.eventually_ne hn)).exists
  exact hne (hz p hp z.2 hz₁.2)

end GraphPoint
end Param
end STLC3
