/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ODELaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace LocalODE
open Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {x : E} {q : C(UnitTime,E)}

variable [CompleteSpace E] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {b : P} {G : P × ℝ × E → E}

/-- Time-dependent analytic vector field, with parameters and time on
one neighbourhood of the centre. The initial value is zero. -/
theorem parameters (hG : AnalyticAt ℝ G (b,0)) :
    ∃ R : P × ℝ → E, AnalyticAt ℝ R (b,0) ∧
      (∀ᶠ p in 𝓝 b, R (p,0) = 0) ∧
      ∀ᶠ z in 𝓝 (b,(0:ℝ)), HasDerivAt (fun t => R (z.1,t))
        (G (z.1,z.2,R z)) z.2 := by
  let W := (P × ℝ) × E
  let U := fun z : W => (z.1.1+b,z.1.2,z.2)
  let Y := fun z : W => (((0:P),(1:ℝ)),G (U z))
  have hu : AnalyticAt ℝ U 0 :=
    (((analytic_fst _).comp (analytic_fst _)).fun_add analyticAt_const).prod
      (((analytic_snd _).comp (analytic_fst _)).prod (analytic_snd _))
  have hy : AnalyticAt ℝ Y 0 :=
    analyticAt_const.prod (hG.comp_of_eq hu (by simp [U]))
  obtain ⟨A⟩ := solver hy
  let L := ContinuousLinearMap.fst ℝ (P × ℝ) E
  let M := ContinuousLinearMap.snd ℝ (P × ℝ) E
  let a := fun p : P => ((p-b,(0:ℝ)),(0:E))
  let v := fun z : P × ℝ => (z.2,a z.1)
  have ha : AnalyticAt ℝ a b :=
    ((analyticAt_id.fun_sub analyticAt_const).prod analyticAt_const).prod analyticAt_const
  have hv : AnalyticAt ℝ v (b,0) := (analytic_snd _).prod (ha.comp_of_eq (analytic_fst _) rfl)
  have hv₀ : v (b,0) = 0 := by simp [v,a]
  let R := fun z => M (A.endAt (v z))
  refine ⟨R,(M.analyticAt _).comp (A.analytic.comp_of_eq hv hv₀),?_,?_⟩
  · have ht := ha.continuousAt.tendsto
    rw [show a b = 0 by simp [a]] at ht
    filter_upwards [ht.eventually A.starts] with p hp
    change M (A.endAt (0,a p)) = _
    rw [hp]
    rfl
  have ht := hv.continuousAt.tendsto
  rw [hv₀] at ht
  filter_upwards [ht.eventually (A.deriv hy),
    ht.eventually (A.projection hy L (0,1) (fun _ => rfl))] with z hz he
  have hd := M.hasFDerivAt.comp_hasDerivAt _ hz
  have h₁ : (A.endAt (v z)).1 = (z.1-b,z.2) := by
    change (A.endAt (v z)).1 = (z.1-b,0) + z.2 • ((0:P),(1:ℝ)) at he
    simpa [Prod.smul_mk,Prod.mk_add_mk] using he
  have h₂ : M (Y (A.endAt (v z))) = G (z.1,z.2,R z) := by
    change G ((A.endAt (v z)).1.1+b,(A.endAt (v z)).1.2,R z) = _
    rw [h₁]
    simp
  rw [h₂] at hd
  exact hd

end LocalODE
end STLC3
