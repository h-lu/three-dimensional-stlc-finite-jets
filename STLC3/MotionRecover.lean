/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionDerivative
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a b : Coeff ι} {X : System m} {l A : ℝ} {x y : State}

def Equation (v : ι → Input m) (X : System m) (a : Coeff ι) (x : State) (q : PathSpace) :=
  ∀ t : UnitTime, q t = x + ∫ s in (0:ℝ)..t.val, rhs v X a q s

lemma recover (hv : ∀ i, InCube (v i)) (X : System m) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a : Coeff ι} {x : State} {q : PathSpace},
      ‖a‖ < r → ‖q‖ < r → Equation v X a x q → path hv X (a,x) = q := by
  have hd := (driver_analytic hv).continuousAt.tendsto
  rw [map_zero] at hd
  have ht : Tendsto (fun z : Coeff ι × PathSpace => (driver hv z.1,z.2)) (𝓝 0) (𝓝 0) :=
    (hd.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp ((ht.eventually X.response.recover).and
    (continuousAt_snd.tendsto.eventually X.response.subst))
  refine ⟨r,hr,?_⟩
  intro a x q ha hq h
  obtain ⟨hs,hs'⟩ := he (a,q) (by rw [mem_ball,dist_zero_right,Prod.norm_def]; exact max_lt ha hq)
  apply hs x
  change q - driver hv a (X.response.lift q) = System.constantPath x
  ext t : 1
  rw [ContinuousMap.sub_apply,driver_eval]
  simp only [hs']
  apply sub_eq_iff_eq_add.mpr
  exact h t

lemma Equation.opposite {q : PathSpace} (h : Equation v X a x q) :
    Equation v X.opposite (-a) x q := by
  intro t
  unfold rhs
  simp only [atTime,Pi.neg_apply,ContinuousMap.neg_apply,System.opposite_velocity,neg_smul,smul_neg,
    neg_neg]
  exact h t

theorem flip (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0:Coeff ι × State), path hv X.opposite (-z.1,z.2) = path hv X z := by
  obtain ⟨r,hr,h⟩ := recover hv X.opposite
  filter_upwards [integral hv X,small_norm (path_analytic hv X).continuousAt (path_zero hv X) hr,
    small_norm (f := (Prod.fst : Coeff ι × State → _)) continuousAt_fst rfl hr] with z he hp ha
  exact h (by rwa [norm_neg]) hp (Equation.opposite he)

end Motion
end STLC3
