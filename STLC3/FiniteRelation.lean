/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MixedSelection

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open Tame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : E → Prop} {b : E} {K : Set E}

/-- A finite test is allowed to depend on the ultrafilter. Compactness
of the set of ultrafilters produces a single tame subrelation that
agrees with the original predicate near the point. -/
theorem FiniteAt.model (hp : FiniteAt P b) :
    ∃ W : E → Prop, Rel W ∧ (∀ z, W z → P z) ∧ ∀ᶠ z in 𝓝 b, P z → W z := by
  classical
  let I := {W : E → Prop // Rel W ∧ ∀ z, W z → P z}
  let V : I → Set E := fun w => {z | P z ∧ ¬w.val z}
  let L : I → Filter E := fun w => 𝓝 b ⊓ 𝓟 (V w)
  have hd : Directed (· ≥ ·) L := by
    intro r s
    let t : I := ⟨_,r.property.1.or s.property.1,fun z hz =>
      hz.elim (r.property.2 z) (s.property.2 z)⟩
    exact ⟨t,inf_le_inf_left _ (principal_mono.mpr (fun _ hz =>
      ⟨hz.1,fun h => hz.2 (Or.inl h)⟩)),inf_le_inf_left _ (principal_mono.mpr
      (fun _ hz => ⟨hz.1,fun h => hz.2 (Or.inr h)⟩))⟩
  by_contra hn
  have hN (w : I) : (L w).NeBot := by
    apply frequently_iff_neBot.mp
    intro he
    exact hn ⟨_,w.property.1,w.property.2,he.mono fun _ h hz =>
      Classical.byContradiction fun h' => h ⟨hz,h'⟩⟩
  let := iInf_neBot_of_directed hd hN
  let u := Ultrafilter.of (⨅ w, L w)
  have hlu (w : I) : (u : Filter E) ≤ L w := (Ultrafilter.of_le _).trans (iInf_le L w)
  let w₀ : I := ⟨_,Rel.const False,fun _ => False.elim⟩
  have hu (w : I) : ∀ᶠ z in u, P z ∧ ¬w.val z :=
    le_principal_iff.mp ((hlu w).trans inf_le_right)
  obtain ⟨W,hW,hg,he⟩ := hp.local ((hlu w₀).trans inf_le_left)
    ((hu w₀).mono fun _ h => h.1) univ_mem
  obtain ⟨z,⟨_,hz⟩,hz'⟩ := ((hu ⟨W,hW,fun z h => (hg z h).2⟩).and he).exists
  exact hz hz'

theorem finite_compact (hc : IsCompact K) (hp : ∀ b ∈ K, FiniteAt P b) :
    ∃ W : E → Prop, Rel W ∧ (∀ z, W z → P z) ∧ ∀ b ∈ K, ∀ᶠ z in 𝓝 b, P z → W z := by
  choose W hw hw' hv using fun x : K => (hp _ x.property).model
  let U := fun x : K => interior {z | P z → W x z}
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior) (by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,mem_interior_iff_mem_nhds.mpr (hv ⟨b,hb⟩)⟩)
  refine ⟨_,Rel.some (ι := t) (fun x => hw x),?_,?_⟩
  · rintro z ⟨x,hx⟩
    exact hw' x _ hx
  intro b hb
  obtain ⟨x,hx,hb'⟩ := mem_iUnion₂.mp (ht hb)
  have hh : ∀ᶠ z in 𝓝 b, P z → W x z := mem_interior_iff_mem_nhds.mp hb'
  exact hh.mono fun _ h hz => ⟨⟨x,hx⟩,h hz⟩

end Param
end STLC3
