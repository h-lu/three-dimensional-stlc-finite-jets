/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackSolution
public import STLC3.PackLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}


/-- A uniform analytic flow, with the initial state left free on
a neighbourhood independent of the small parameter. -/
theorem pack_flow [CompleteSpace E] {G : α × E → E} (h : Pack u G) :
    ∃ r : α × ℝ × E → E, Pack u r ∧ Tendsto r (box u (ℝ × E)) (𝓝 0) ∧
      (∀ᶠ z in box u E, r (z.1,0,z.2) = z.2) ∧
      ∀ᶠ z in box u (ℝ × E),
        HasDerivAt (fun t => r (z.1,t,z.2.2)) (G (z.1,r z)) z.2.1 := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  let := FiniteDimensional.completeSpace ℝ P
  let H := fun z : (P × E) × ℝ × E => F (z.1.1,z.1.2+z.2.2)
  have hH : AnalyticAt ℝ H ((d,0),0) := by
    have ha := (analytic_fst _).comp (analytic_fst ((d,(0:E)),((0:ℝ),(0:E))))
    have hx := (analytic_snd _).comp (analytic_fst ((d,(0:E)),((0:ℝ),(0:E))))
    have hy := (analytic_snd _).comp (analytic_snd ((d,(0:E)),((0:ℝ),(0:E))))
    exact hF.comp_of_eq (ha.prod (hx.fun_add hy)) (by simp)
  obtain ⟨R,hR,h₀,hD⟩ := LocalODE.parameters hH
  let r := fun z : α × ℝ × E => z.2.2 + R ((b z.1,z.2.2),z.2.1)
  have hv := pack_fst u ℝ E
  have hx := pack_snd u ℝ E
  have ht : Tendsto (fun z : α × ℝ × E => ((b z.1,z.2.2),z.2.1)) (box u (ℝ × E))
      (𝓝 ((d,0),0)) :=
    ((hb.comp tendsto_fst).prodMk_nhds (pack_input hx (Eventually.of_forall fun _ => rfl))).prodMk_nhds
      (pack_input hv (Eventually.of_forall fun _ => rfl))
  have hr : Pack u r := hx.add ((((pack_param _ hb).prod hx).prod hv).bind ht hR)
  have hi : ∀ᶠ z in box u E, r (z.1,0,z.2) = z.2 := by
    have hz : Tendsto (fun z : α × E => (b z.1,z.2)) (box u E) (𝓝 (d,0)) :=
      (hb.comp tendsto_fst).prodMk_nhds tendsto_snd
    filter_upwards [hz.eventually h₀] with z hz
    exact (congrArg (z.2 + ·) hz).trans (add_zero _)
  have hl := pack_input hr ((box_zero u E).eventually hi)
  refine ⟨r,hr,hl,hi,?_⟩
  have hy : Tendsto (fun z => (z.1,r z)) (box u (ℝ × E)) (box u E) := tendsto_fst.prodMk hl
  filter_upwards [ht.eventually hD,hy.eventually he] with z hz he
  rw [he]
  exact hz.const_add _

end Tame.Preparation
end STLC3
