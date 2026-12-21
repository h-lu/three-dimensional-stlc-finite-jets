/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectCenter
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
theorem window :
    ∃ (f : ℝ → ℝ) (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (p : ℝ → E) (b : E) (U : E × ℝ → ℝ),
      FiniteGerm f ∧ one.Tuple p ∧ Tendsto p (𝓝[>] 0) (𝓝 b) ∧
      (∀ y, AnalyticAt ℝ U (b,y)) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, |y| ≤ 8 →
        A (s,f s+defect A f s*y) = U (p s,y) := by
  obtain ⟨E,_,_,_,p,b,U,c,S,hp,ht,hU,hc,hS,hs,hv,he⟩ := H.prepare
  have hh := hv.abs
  rw [abs_zero] at hh
  obtain ⟨g,hg,hg'⟩ := he.and (hh.eventually_le_const zero_lt_one)
  change ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ tube A g s,
    A (s,y) = U (p s,(y-c s)/S s) ∧ |(y-c s)/S s| ≤ 1 at hg'
  obtain ⟨f,hf,hfg,hf'⟩ := H.refine_tube hg hS (hg'.mono fun _ h y hy => (h y hy).2)
  have ha := H.moved_center hf hc hS hv hf'
  let P := fun s => (p s,(f s-c s)/S s,defect A f s/S s)
  let V := fun z : (E × ℝ × ℝ) × ℝ => U (z.1.1,z.1.2.1+z.1.2.2*z.2)
  have hP : one.Tuple P := hp.prod ((one.tuple_scalar (one.div (one.sub hf.known hc) hS)).prod
    (one.tuple_scalar (one.div (H.toLaw.residual hf).known hS)))
  refine ⟨f,E × ℝ × ℝ,inferInstance,inferInstance,inferInstance,P,(b,0,0),V,
    hf,hP,ht.prodMk_nhds (ha.prodMk_nhds hf'),fun y => ?_,?_⟩
  · have h := analytic_fst ((b,(0:ℝ),(0:ℝ)),y)
    have h' := (analytic_snd _).comp h
    exact hU.comp_of_eq (((analytic_fst _).comp h).prod
      (((analytic_fst _).comp h').fun_add (((analytic_snd _).comp h').fun_mul
        (analytic_snd _)))) (by simp)
  filter_upwards [hg',hfg] with s h₀ h₁ y hy
  have hm : f s + defect A f s*y ∈ tube A f s := by
    change |f s+defect A f s*y-f s| ≤ _
    rw [add_sub_cancel_left,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  rw [(h₀ _ (h₁ hm)).1]
  unfold V P
  simp only
  congr 2
  ring

end Missing
end Singular
end STLC3
