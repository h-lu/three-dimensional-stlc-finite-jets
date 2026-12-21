/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CutFilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

open Sturm

universe u
variable {α : Type u} {l : Filter α} {K : Base l} {P : α → ℝ → Prop}

/-- Stability under all parameter substitutions over the given base. -/
def FibreTest (K : Base l) (P : α → ℝ → Prop) :=
  ∀ ⦃β : Type u⦄ ⦃g : Filter β⦄ (L : Base g) ⦃e : β → α⦄, Tendsto e g l →
    (∀ ⦃a⦄, K.known a → L.known (fun x => a (e x))) →
    ∀ ⦃b⦄, L.known b → Fixed g (fun x => P (e x) (b x))

namespace FibreTest

lemma bounded (h : FibreTest K P) (hu : ∃ᶠ x in l, ∃ y ∈ Ioo (-1:ℝ) 1, P x y) :
    ∃ a, K.known a ∧ ∀ᶠ x in l, P x (a x) := by
  classical
  obtain ⟨v,hv,hv'⟩ := ultra hu
  let y := fun x => if h : ∃ y ∈ Ioo (-1:ℝ) 1, P x y then h.choose else 0
  have hy : ∀ᶠ x in v, y x ∈ Ioo (-1:ℝ) 1 ∧ P x (y x) := by
    filter_upwards [hv'] with x hx
    simpa only [y,dite_eq_left hx] using hx.choose_spec
  by_cases he : ∃ a, K.known a ∧ ∀ᶠ x in v, y x = a x
  · obtain ⟨a,ha,ha'⟩ := he
    refine ⟨a,ha,(h K tendsto_id (fun _ hh => hh) ha).holds hv ?_⟩
    filter_upwards [hy,ha'] with x hx hx'
    exact hx' ▸ hx.2
  let w := Ultrafilter.map (fun x => (x,y x)) v
  have hc : OpenCut K w := by
    constructor
    · unfold w
      rw [Ultrafilter.coe_map,tendsto_map'_iff]
      exact tendsto_id'.mpr hv
    · exact hy.mono fun _ hx => hx.1
    intro a ha
    exact (show ∀ᶠ x in v, y x ≠ a x from
      Ultrafilter.eventually_not.mpr fun hh => he ⟨a,ha,hh⟩)
  obtain ⟨L,hL,ht⟩ := hc.cut.extend
  have hf := h L hc.proj (fun _ ha => hL (K.pull_known hc.proj ha)) ht
  exact hc.choose (hf.holds hc.le (hy.mono fun _ hx => hx.2))

def expand (r : ℝ) := r/(1-|r|)

lemma onto (y : ℝ) : ∃ r ∈ Ioo (-1:ℝ) 1, expand r = y := by
  have hp : 0 < 1 + |y| := by positivity
  refine ⟨y/(1+|y|),?_,?_⟩
  · rw [mem_Ioo,← abs_lt,abs_div,abs_of_pos hp]
    exact (div_lt_one hp).mpr (by linarith)
  unfold expand
  rw [abs_div,abs_of_pos hp,show 1 - |y|/(1+|y|) = 1/(1+|y|) by field_simp; ring]
  field_simp

/-- A real existential witness is selectable in the original base. -/
theorem choose (h : FibreTest K P) (hu : ∃ᶠ x in l, ∃ y, P x y) :
    ∃ a, K.known a ∧ ∀ᶠ x in l, P x (a x) := by
  have hk : FibreTest K (fun x y => P x (expand y)) := by
    intro β g L e he hL a ha
    exact h L he hL (L.div ha (L.sub (L.const 1) (L.abs ha)))
  obtain ⟨a,ha,hh⟩ := hk.bounded (hu.mono fun x hx => by
    obtain ⟨y,hy⟩ := hx
    obtain ⟨r,hr,he⟩ := onto y
    exact ⟨r,hr,he.symm ▸ hy⟩)
  exact ⟨_,K.div ha (K.sub (K.const 1) (K.abs ha)),hh⟩

theorem fixed (h : FibreTest K P) : Fixed l (fun x => ∃ y, P x y) := by
  by_cases he : ∃ᶠ x in l, ∃ y, P x y
  · obtain ⟨a,_,ha⟩ := h.choose he
    exact ⟨True,ha.mono fun _ hx => propext (iff_true_intro ⟨_,hx⟩)⟩
  exact ⟨False,(not_frequently.mp he).mono fun _ hx => propext (iff_false_intro hx)⟩

end FibreTest
end Tame
end STLC3
