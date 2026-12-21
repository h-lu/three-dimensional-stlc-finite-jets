/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ODEParameters
public import STLC3.PackDerivative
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

/-- A common neighbourhood for the actual solutions. Time and
the variable being solved for are distinct coordinates of the box. -/
theorem pack_solution [CompleteSpace E] {G : α × ℝ × E → E} (h : Pack u G) :
    ∃ r : α × ℝ → E, Pack u r ∧ Tendsto r (box u ℝ) (𝓝 0) ∧
      (∀ᶠ i in u, r (i,0) = 0) ∧
      ∀ᶠ z in box u ℝ, HasDerivAt (fun t => r (z.1,t)) (G (z.1,z.2,r z)) z.2 := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  let := FiniteDimensional.completeSpace ℝ P
  obtain ⟨R,hR,h₀,hD⟩ := LocalODE.parameters hF
  let r := fun z : α × ℝ => R (b z.1,z.2)
  have ht : Tendsto (fun z : α × ℝ => (b z.1,z.2)) (box u ℝ) (𝓝 (d,0)) :=
    (hb.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hr : Pack u r := ((pack_param ℝ hb).prod (pack_var u ℝ)).bind ht hR
  have hs : ∀ᶠ i in u, r (i,0) = 0 := hb.eventually h₀
  have hl : Tendsto r (box u ℝ) (𝓝 0) := pack_limit hr
    (tendsto_const_nhds.congr' (EventuallyEq.symm hs))
  refine ⟨r,hr,hl,hs,?_⟩
  have hy : Tendsto (fun z : α × ℝ => (z.1,z.2,r z)) (box u ℝ) (box u (ℝ × E)) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds hl)
  filter_upwards [ht.eventually hD,hy.eventually he] with z hz he
  rw [he]
  exact hz

theorem pack_sqrt (h : Pack u f) (ht : Tendsto f (box u V) (𝓝 C)) (hc : 0 < C) :
    Pack u (fun z => Real.sqrt (f z)) :=
  (h.rpow ht hc (1/2)).congr (Eventually.of_forall fun _ => (Real.sqrt_eq_rpow _).symm)

theorem pack_sqrt_nonzero (h : Pack u f) {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ i in u, c ≤ f (i,0)) : Pack u (fun z => Real.sqrt (f z)) := by
  obtain ⟨C,hC⟩ := h.limit
  exact pack_sqrt h hC (hc.trans_le (ge_of_tendsto (hC.comp (box_zero u V)) hf))

end Tame.Preparation
end STLC3
