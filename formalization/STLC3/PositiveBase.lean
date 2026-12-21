/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RegularBase

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
open RayHeight

lemma localize {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0:ℝ), P r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 r, P s := by
  obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hu] with x hx
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) he

lemma Laurent.analytic {f : ℝ → ℝ} {d : ℕ} {k : ℤ} (h : Laurent f d k) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AnalyticAt ℝ f r := by
  obtain ⟨hd,u,hu,_,he⟩ := h
  have ht := root_near hd
  have he' : ∀ᶠ r in 𝓝[>] (0:ℝ), f r = root d r ^ k * u (root d r) := by
    filter_upwards [ht.eventually he,self_mem_nhdsWithin] with r hr hp
    rwa [root_pow hd (show 0 < r from hp).le] at hr
  filter_upwards [localize he',(ht.mono_right nhdsWithin_le_nhds).eventually
    hu.eventually_analyticAt,self_mem_nhdsWithin] with r hr hx hp
  change 0 < r at hp
  have hv : AnalyticAt ℝ (root d) r := real_power_analytic hp _
  exact ((hv.fun_zpow (n := k) (root_pos d hp).ne').fun_mul (hx.comp hv)).congr
    (EventuallyEq.symm hr)

def single := Base.total (pure () : Ultrafilter Unit)

lemma unit_tendsto :
    Tendsto (fun r => ((),r)) (𝓝[>] (0:ℝ)) (near ((pure () : Ultrafilter Unit) : Filter Unit)) := by
  intro s hs
  rw [mem_curry_iff] at hs
  simpa using! hs

def one : Base (𝓝[>] (0:ℝ)) := (field single).pull unit_tendsto

lemma identity : one.known id := (field single).pull_known unit_tendsto (radius single)

lemma series {f : ℝ → ℝ} (hf : one.known f) :
    Vanishes f ∨ ∃ d k, Laurent f d k := by
  obtain ⟨g,hg,he⟩ := hf
  rcases ramified (K := single) hg with h|⟨d,k,h⟩
  · exact Or.inl (he.symm.trans (unit_tendsto.eventually h))
  have ht : Laurent (fun r => g ((),r)) d k := by
    simpa using h.laurent
  obtain ⟨hd,u,hu,h₀,hh⟩ := ht
  refine Or.inr ⟨d,k,hd,u,hu,h₀,?_⟩
  filter_upwards [hh,(powers hd).eventually he] with s hs hs'
  exact hs'.symm.trans hs

theorem regular : Regular one where
  point := one.tuple_scalar identity
  localize := fun _ h => localize h
  scalar := by
    intro f hf
    rcases series hf with h|⟨_,_,h⟩
    · exact (localize h).mono fun _ hx =>
        (analyticAt_const (v := (0:ℝ))).congr (EventuallyEq.symm hx)
    exact h.analytic

theorem of_func {f : ℝ → ℝ} (hf : Func f) :
    Vanishes f ∨ ∃ d k, Laurent f d k := series (hf one regular.point).scalar

end Tame.Radius
end STLC3
