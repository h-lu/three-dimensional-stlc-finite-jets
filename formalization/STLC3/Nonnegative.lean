/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CriticalTest
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open SecondOrder

variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {F : Frame}
    {t ρ : Times n} {a : State} {L : Plane →L[ℝ] ℝ} {l : ℝ}

def unit (j : Fin n) : Times n := Pi.single j 1

lemma unit_apply (j k : Fin n) : unit j k = if k = j then 1 else 0 := by
  simp [unit,Pi.single_apply]

lemma unit_charge (ρ : Times n) (j : Fin n) : charge ρ (unit j) = ρ j := by
  simp [charge,unit_apply]

lemma unit_active {j : Fin n} (h : 0 < t j) : Active t (unit j) := by
  intro k hk
  rw [unit_apply,ite_eq_right (show k ≠ j by rintro rfl; exact h.ne' hk)]

def Marginal (F : Frame) (i : Fin n → Label m) (X : System m)
    (l : ℝ) (ρ : Times n) (a : State) (L : Plane →L[ℝ] ℝ) (t : Times n) :=
  ∀ j, 0 ≤ gradient (scalarEnd F i X) (unit j) ((a,L),t) + l * ρ j

lemma gradient_at (he : AnalyticAt ℝ (endpoint i X a) t) (v : Times n) :
    gradient (scalarEnd F i X) v ((a,L),t) =
      F.normal L (fderiv ℝ (endpoint i X a) t v) :=
  DFunLike.congr_fun ((F.normal L).hasFDerivAt.comp t he.differentiableAt.hasFDerivAt).fderiv v

theorem marginal {D : PriceData X} {b : ℝ≥0} {x : Plane} {s : State × ℝ}
    (h : D.Optimal F b l x s (plan i ρ t)) (ht : (plan i ρ t).time < D.T)
    (hd : HasFDerivAt (D.value F b l) L x) :
    Marginal F i X l ρ s.1 L t := by
  intro j
  rw [gradient_at (analytic_time h.fits),← unit_charge ρ j]
  let v := unit j
  let o := fun r : ℝ => (plan i ρ (t+r • v)).record X s
  refine h.minimizes.one_sided hd (p := o) (by simp [o]) ?_ ?_ ?_
  · simpa only [o,Plan.record,finish] using along_deriv (analytic_time h.fits) v
  · have hc := ((hasDerivAt_id' (0:ℝ)).mul_const (charge ρ v)).const_add (plan i ρ t).cost
    simpa only [o,Plan.record,affine_cost,one_mul] using hc
  · rw [time] at ht
    have h₁ := (show ContinuousAt (fun r : ℝ => ∑ k, (t + r • v) k) 0 by
      fun_prop).tendsto.eventually_le_const (show (∑ k, (t+(0:ℝ) • v) k) < D.T by simpa using ht)
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hr'
    refine offer h h.source ⟨positive.mpr ?_,by rwa [time]⟩
    intro k
    have hv : 0 ≤ v k := by unfold v; rw [unit_apply]; split <;> simp
    exact add_nonneg (positive.mp h.pos k) (mul_nonneg (show 0 < r from hr').le hv)

lemma marginal_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → State} {g : E → (Plane →L[ℝ] ℝ)} {l : E → ℝ} {ρ d : E → Times n}
    (he : AnalyticAt ℝ (pairEnd i X) (q 0,d 0))
    (hq : AnalyticAt ℝ q 0) (hg : AnalyticAt ℝ g 0)
    (hl : AnalyticAt ℝ l 0) (hr : AnalyticAt ℝ ρ 0) (hd : AnalyticAt ℝ d 0) :
    FiniteTest (fun z => Marginal F i X (l z) (ρ z) (q z) (g z) (d z)) := by
  apply FiniteTest.all
  intro j
  have hφ := analytic_gradient (scalar_analytic (F := F) he (g 0)) (unit j)
  exact FiniteTest.le analyticAt_const ((hφ.comp_of_eq ((hq.prod hg).prod hd) rfl).fun_add
    (hl.fun_mul (((ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ).analyticAt _).comp hr)))

end Times
end STLC3
