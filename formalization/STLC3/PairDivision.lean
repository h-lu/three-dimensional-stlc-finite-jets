/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TermDiff
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

variable {f g u v : α → ℝ}

open Companion

/-- Divide in S by S² − y S − w and set S = a, y = a − b, w = ab.
The two remainder coefficients use just the small variable a − b. -/
theorem Form.quadratic (hf : Form K (fun x => (a x,b x)) f)
    (hw : K.known (fun x => a x*b x)) :
    ∃ A B, Form K (fun x => a x-b x) A ∧ Form K (fun x => a x-b x) B ∧
      ∀ᶠ x in l, f x = A x + a x * B x := by
  obtain ⟨hz,P,_,_,_,p,r,F,hp,ht,hf,he⟩ := hf
  let E := (P × ℝ) × ℝ
  let g := fun z : E × ℝ => (z.1.1.1+r,(z.2,z.2-z.1.2))
  have hg : AnalyticAt ℝ g 0 := by
    have h₁ := analytic_fst (0:E × ℝ)
    have h₂ := (analytic_fst _).comp h₁
    have h₃ := (analytic_fst _).comp h₂
    have h₄ := (analytic_snd _).comp h₁
    exact (h₃.fun_add analyticAt_const).prod ((analytic_snd _).prod ((analytic_snd _).fun_sub h₄))
  let c := fun (z : E) (i : Fin 2) => if i = 0 then -z.1.2 else -z.2
  have hc : AnalyticAt ℝ c 0 := by
    apply AnalyticAt.pi (f := fun i z => c z i)
    intro i
    unfold c
    by_cases hi : i = 0
    · simp only [hi,ite_true]
      exact ((analytic_snd _).comp (analytic_fst _)).fun_neg
    simp only [ite_eq_right hi]
    exact (analytic_snd _).fun_neg
  have hc₀ : c 0 = 0 := by ext; simp [c]
  obtain ⟨Q,R,_,hR,hq⟩ := divide_monic (hf.comp_of_eq hg (by simp [g])) hc hc₀
  have ha : Tendsto a l (𝓝 0) := hz.fst_nhds
  have hb : Tendsto b l (𝓝 0) := hz.snd_nhds
  have hy : Tendsto (fun x => a x-b x) l (𝓝 0) := by simpa using ha.sub hb
  have hw' : Tendsto (fun x => a x*b x) l (𝓝 0) := by simpa using ha.mul hb
  have hp' : Tendsto (fun x => p x-r) l (𝓝 0) := by
    simpa using ht.sub (tendsto_const_nhds (x := r))
  let d := fun x => ((p x-r,a x*b x),a x-b x)
  have hd : Tendsto d l (𝓝 0) := (hp'.prodMk_nhds hw').prodMk_nhds hy
  have hk : Form K (fun x => a x-b x) d :=
    (((Form.param hy hp ht).sub (Form.const _ hy r)).prod (Form.scalar hy hw hw')).prod
      (Form.coord K hy)
  have h (i : Fin 2) := (hk.bind hd hR).linear (ContinuousLinearMap.proj i)
  refine ⟨_,_,h 0,h 1,?_⟩
  filter_upwards [he,(hd.prodMk_nhds ha).eventually hq] with x hx hx'
  have hz' : poly (c (d x)) (a x) = 0 := by
    simp [poly,ev_apply,c,d,Fin.sum_univ_two]
    ring
  rw [hx]
  simpa [g,hz',ev_apply,Fin.sum_univ_two,d] using hx'

end Tame
end STLC3
