/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

namespace Missing
variable (H : Missing A)

include H in
lemma change :
    ∃ (f : ℝ → ℝ) (d : ℕ) (V : ℝ × ℝ → ℝ) (r g : ℝ → ℝ),
      FiniteGerm f ∧ 0 < d ∧ (∀ y, AnalyticAt ℝ V (0,y)) ∧
      AnalyticAt ℝ r 0 ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), rate A f (s^d) = r s ∧ defect A f (s^d) = g s ∧
        ∀ y : ℝ, |y| ≤ 8 → A (s^d,f (s^d)+defect A f (s^d)*y) = V (s,y) := by
  obtain ⟨f,E,_,_,_,p,b,U,hf,hp,ht,hU,he⟩ := H.window
  have hr := H.toLaw.rate_finite hf (H.missing hf)
  have hg := H.toLaw.residual hf
  obtain ⟨c,hc⟩ := hr.finite
  obtain ⟨a,ha⟩ := hg.finite
  obtain ⟨d,hd,P,hP,h₀,hP'⟩ := tuple_reparam
    (hp.prod ((one.tuple_scalar hr.known).prod (one.tuple_scalar hg.known)))
    (ht.prodMk_nhds (hc.prodMk_nhds ha))
  let V := fun z : ℝ × ℝ => U ((P z.1).1,z.2)
  have h₂ := (analytic_snd _).comp hP
  refine ⟨f,d,V,_,_,hf,hd,fun y => ?_,(analytic_fst _).comp h₂,
    (analytic_snd _).comp h₂,?_⟩
  · exact (hU y).comp_of_eq (((analytic_fst _).comp (hP.comp_of_eq
      (analytic_fst ((0:ℝ),y)) rfl)).prod (analytic_snd _)) (by simp [h₀])
  filter_upwards [hP',(powers hd).eventually he] with s hs hh
  change (p (s^d),rate A f (s^d),defect A f (s^d)) = P s at hs
  simp only [V,Function.comp_apply,← hs]
  exact ⟨trivial,trivial,hh⟩

end Missing
end Singular
end STLC3
