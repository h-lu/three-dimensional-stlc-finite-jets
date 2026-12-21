/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateOrder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius

variable {P : ℝ × ℝ → Prop}

/-- A polynomially small second parameter works in an iterated
one-sided neighborhood. The first parameter is not ramified. -/
theorem Rel.power_corner (h : Rel P)
    (he : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), P (u,x)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x ∈ Ioc 0 (u^k), P (u,x) := by
  have hr := Func.fst (E := ℝ) (F := ℝ)
  have hd := Func.snd (E := ℝ) (F := ℝ)
  have a := Func.fst (E := ℝ × ℝ) (F := ℝ)
  have b := Func.snd (E := ℝ × ℝ) (F := ℝ)
  have hm := (((Func.const 0).lt b).and (b.le (hd.comp a))).imp (h.comp ((hr.comp a).prod b))
  have hh := (((Func.const 0).lt hd).and (hd.le hr)).and hm.univ
  obtain ⟨d,hd,hh⟩ := hh.select regular.point (by
    apply Eventually.frequently
    filter_upwards [he,self_mem_nhdsWithin] with u hu hu'
    obtain ⟨η,hη,he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
    refine ⟨min u (η/2),⟨lt_min hu' (half_pos hη),min_le_left _ _⟩,?_⟩
    intro x hx
    exact he' ⟨hx.1,hx.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη))⟩)
  have ht : Tendsto d (𝓝[>] 0) (𝓝 0) := squeeze_zero'
    (hh.mono (fun _ h => h.1.1.le)) (hh.mono (fun _ h => h.1.2))
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨k,hk,hk'⟩ := System.Study.floor_power hd.scalar (hh.mono fun _ h => h.1.1) ht
  refine ⟨k,hk,?_⟩
  filter_upwards [hh,hk'] with u hu hk x hx
  exact hu.2 x ⟨hx.1,hx.2.trans hk⟩

lemma positive_floor {d : ℝ → ℝ} (hd : one.known d)
    (hh : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < d x) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), x^k ≤ d x := by
  rcases one.dichotomy identity hd with he|he
  · exact ⟨1,one_pos,by simpa using he⟩
  have ht : Tendsto d (𝓝[>] 0) (𝓝 0) := squeeze_zero'
    (hh.mono fun _ h => h.le) (he.mono fun _ h => h.le)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact System.Study.floor_power hd hh ht

/-- A positive witness for each small radius can be chosen uniformly
bounded below throughout every multiplicative annulus. -/
lemma Rel.annulus (h : Rel P) {c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ d, 0 < d ∧ P (x,d)) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), ∃ b : ℝ, 0 < b ∧ ∀ x ∈ Icc p (c*p),
      ∃ d, b ≤ d ∧ P (x,d) := by
  obtain ⟨d,hd,hh⟩ := (((Func.const 0).lt Func.snd).and h).select regular.point he.frequently
  obtain ⟨k,_,hk⟩ := positive_floor hd.scalar (hh.mono fun _ h => h.1)
  obtain ⟨η,hη,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.and hk)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη hc)] with p hp
  refine ⟨p^k,pow_pos hp.1 k,?_⟩
  intro x hx
  obtain ⟨hm,hb⟩ := h ⟨hp.1.trans_le hx.1,hx.2.trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hc).mp hp.2))⟩
  exact ⟨_,(pow_le_pow_left₀ hp.1.le hx.1 k).trans hb,hm.2⟩

end Tame
end STLC3
