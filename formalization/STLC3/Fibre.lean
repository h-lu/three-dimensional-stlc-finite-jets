/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Regularize

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A E H : Type*} [NormedAddCommGroup A] [NormedAddCommGroup E] [NormedAddCommGroup H]
  {s : Set A} {x : A → E} {a : A} {P : Data A E → Prop}

/-- The parameter is held fixed, time tends to zero from above, and
the remaining coordinates tend to x. -/
def fibre (a : A) (x : E) : Filter (Data A E) :=
  map (fun z : E × ℝ => ((a,z.1),z.2)) (𝓝 x ×ˢ 𝓝[>] (0:ℝ))

def fibres (s : Set A) (x : A → E) :=
  (residual A ⊓ 𝓟 s).bind (fun p => fibre p (x p))

omit [NormedAddCommGroup A] in
lemma fibre_pos (a : A) (z : E) : ∀ᶠ w in fibre a z, 0 < w.2 :=
  eventually_map.mpr (tendsto_snd.eventually eventually_mem_nhdsWithin)

lemma fibre_le (a : A) (z : E) : fibre a z ≤ 𝓝 ((a,z),(0:ℝ)) :=
  (show Tendsto (fun w : E × ℝ => ((a,w.1),w.2))
    (𝓝 z ×ˢ 𝓝[>] (0:ℝ)) (𝓝 ((a,z),0)) from
    (tendsto_const_nhds.prodMk_nhds tendsto_fst).prodMk_nhds
      (tendsto_snd.mono_right nhdsWithin_le_nhds))

lemma fibres_pos (s : Set A) (x : A → E) : ∀ᶠ w in fibres s x, 0 < w.2 :=
  eventually_bind.mpr (Eventually.of_forall fun p => fibre_pos p (x p))

lemma fibres_iff :
    (∃ᶠ z in fibres s x, P z) ↔ Large {p ∈ s | ∃ᶠ z in fibre p (x p), P z} := by
  rw [fibres,frequently_bind,frequently_inf_principal]
  rfl

omit [NormedAddCommGroup A] in
lemma fibre_map {G : E → H} {e : E} (a : A) (hg : ContinuousAt G e) :
    Tendsto (fun z : Data A E => ((z.1.1,G z.1.2),z.2)) (fibre a e) (fibre a (G e)) := by
  rw [fibre,fibre,tendsto_map'_iff]
  exact (tendsto_map (f := fun w : H × ℝ => ((a,w.1),w.2))).comp
    (hg.tendsto.prodMap (tendsto_id (x := 𝓝[>] (0:ℝ))))

lemma fibres_map {G : E → H} (s : Set A) (x : A → E) (hg : Continuous G) :
    Tendsto (fun z : Data A E => ((z.1.1,G z.1.2),z.2)) (fibres s x) (fibres s (G ∘ x)) := by
  intro U hu
  rw [mem_map]
  obtain ⟨t,ht,ht'⟩ := mem_bind.mp hu
  exact mem_bind.mpr ⟨t,ht,fun p hp => (fibre_map p hg.continuousAt) (ht' p hp)⟩

section

/-- The simultaneous witness ultrafilter retains nonmeagre sets of
parameters for every event. -/
theorem GraphPoint.ultra (ha : GraphPoint s x a) (hp : ∀ p ∈ s, ∃ᶠ z in fibre p (x p), P z) :
    ∃ u : Ultrafilter (Data A E), (u : Filter _) ≤ fibres s x ∧
      (u : Filter _) ≤ 𝓝 ((a,x a),(0:ℝ)) ∧ ∀ᶠ z in u, P z := by
  have h : ∃ᶠ z in fibres s x ⊓ 𝓝 ((a,x a),(0:ℝ)), P z := by
    intro hn
    obtain ⟨U,hU,V,hV,hUV⟩ := eventually_inf.mp hn
    obtain ⟨W,hW,hW',hsub⟩ := _root_.mem_nhds_iff.mp hV
    have ht : ContinuousAt (fun z : A × E => (z,(0:ℝ))) (a,x a) := by fun_prop
    have hl := ha.retain (ht.tendsto.eventually (eventually_mem_set.mpr (hW'.mem_nhds hsub)))
    have hh : ∃ᶠ z in fibres s x, z ∈ W ∧ P z := by
      apply fibres_iff.mpr
      refine hl.mono fun p hp' => ⟨hp'.1,?_⟩
      exact ((eventually_mem_set.mpr (hW'.mem_nhds hp'.2)).filter_mono
        (fibre_le p (x p))).and_frequently (hp p hp'.1)
    obtain ⟨z,⟨hw,hz⟩,hu⟩ := (hh.and_eventually (eventually_mem_set.mpr hU)).exists
    exact hUV z ⟨hu,hW hw⟩ hz
  obtain ⟨u,hu,he⟩ := Sturm.ultra h
  exact ⟨u,hu.trans inf_le_left,hu.trans inf_le_right,he⟩

end
end Param
end STLC3
