/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceCoordinates
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open SecondOrder
namespace Times
variable {m n : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
    {l : ℝ} {x : Plane} {L : Plane →L[ℝ] ℝ} {s : State × ℝ}
    {i : Fin n → Label m} {ρ t v : Times n} {a : State}

def scalarEnd (F : Frame) (i : Fin n → Label m) (X : System m)
    (z : (State × (Plane →L[ℝ] ℝ)) × Times n) :=
  F.normal z.1.2 (endpoint i X z.1.1 z.2)

/-- Necessary conditions in the duration variables. They can be
tested without quantifying over alternative words. -/
structure Critical (F : Frame) (i : Fin n → Label m) (X : System m)
    (l : ℝ) (ρ : Times n) (a : State) (L : Plane →L[ℝ] ℝ) (t : Times n) : Prop where
  pos : ∀ j, 0 ≤ t j
  analytic : AnalyticAt ℝ (fun z : State × Times n => endpoint i X z.1 z.2) (a,t)
  first : ∀ v, Active t v → gradient (scalarEnd F i X) v ((a,L),t) + l * charge ρ v = 0
  second : ∀ v, Active t v → F.horizontalDeriv (endpoint i X a) t v = 0 →
    0 ≤ F.H L (endpoint i X a) t v v

theorem critical (h : D.Optimal F b l x s (plan i ρ t)) (ht : (plan i ρ t).time < D.T)
    (hd : HasFDerivAt (D.value F b l) L x) :
    Critical F i X l ρ s.1 L t := by
  refine ⟨positive.mp h.pos,analytic_pair h.fits,?_,fun _ => kernel h ht hd⟩
  intro v hv
  have he := (F.normal L).hasFDerivAt.comp t (analytic_time h.fits).differentiableAt.hasFDerivAt
  have hh : gradient (scalarEnd F i X) v ((s.1,L),t) =
      F.normal L (fderiv ℝ (endpoint i X s.1) t v) := DFunLike.congr_fun he.fderiv v
  rw [hh]
  exact stationary h ht hd hv

lemma Critical.scalar (h : Critical F i X l ρ a L t) :
    AnalyticAt ℝ (scalarEnd F i X) ((a,L),t) := by
  have he := h.analytic.comp (x := ((a,L),t))
    (f := fun z : (State × (Plane →L[ℝ] ℝ)) × Times n => (z.1.1,z.2))
    (((analytic_fst _).comp (analytic_fst _)).prod (analytic_snd _))
  change AnalyticAt ℝ (fun z => F.Z (endpoint i X z.1.1 z.2) - z.1.2 (F.P (endpoint i X z.1.1 z.2))) ((a,L),t)
  exact ((F.Z.analyticAt _).comp he).fun_sub
    (analytic_eval ((analytic_snd _).comp (analytic_fst _)) ((F.P.analyticAt _).comp he))

lemma Critical.time (h : Critical F i X l ρ a L t) :
    AnalyticAt ℝ (endpoint i X a) t :=
  h.analytic.comp (f := fun u => (a,u)) (analyticAt_const.prod analyticAt_id)

def kernelSpace (t : Times n) (Y : Times n →L[ℝ] Plane) : Submodule ℝ (Times n) where
  carrier := {v | Active t v ∧ Y v = 0}
  zero_mem' := ⟨fun _ _ => rfl,map_zero Y⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨fun j hj => by simp [hu j hj,hv j hj], by rw [map_add,hu',hv',add_zero]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨fun j hj => by simp [hu j hj], by rw [map_smul,hu',smul_zero]⟩

lemma mem_kernelSpace {Y : Times n →L[ℝ] Plane} :
    v ∈ kernelSpace t Y ↔ Active t v ∧ Y v = 0 := Iff.rfl

section
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {d : J → Times n} {A : J →L[ℝ] Times n} {p : J}

omit [NormedSpace ℝ J] in
lemma Active.near (hv : Active (d p) v) (hd : ContinuousAt d p) :
    ∀ᶠ y in 𝓝 p, Active (d y) v := by
  refine eventually_all.mpr fun k => ?_
  by_cases h : d p k = 0
  · exact Eventually.of_forall (fun _ _ => hv k h)
  exact (((continuous_apply k).continuousAt.comp hd).tendsto.eventually (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem h)).mono
    (fun _ hy he => False.elim (hy he))

lemma active_diff (hd : HasFDerivAt d A p) (hp : ∀ᶠ y in 𝓝 p, ∀ k, 0 ≤ d y k)
    (w : J) : Active (d p) (A w) := by
  intro k hk
  have hv := (ContinuousLinearMap.proj k : Times n →L[ℝ] ℝ).hasFDerivAt.comp p hd
  have hv' : HasFDerivAt (fun y => d y k)
      ((ContinuousLinearMap.proj k : Times n →L[ℝ] ℝ).comp A)
      (p+(0:ℝ) • w) := by rw [zero_smul,add_zero]; exact hv
  have he := hv'.comp_hasDerivAt (f := fun r : ℝ => p + r • w) 0 (along p w 0)
  change HasDerivAt (fun r : ℝ => d (p+r • w) k) (A w k) 0 at he
  have hm : IsLocalMin (fun r : ℝ => d (p+r • w) k) 0 := by
    filter_upwards [(along_tendsto p w).eventually hp] with r hr
    simpa [hk] using hr k
  exact he.deriv.symm.trans hm.deriv_eq_zero

end
end Times
end STLC3
