/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackNormalize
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

omit [NormedSpace ℝ V] in
lemma box_local {R : α × V → Prop} (h : ∀ᶠ z in box u V, R z) :
    ∀ᶠ z in box u V, ∀ᶠ y in 𝓝 z.2, R (z.1,y) := by
  obtain ⟨r,hr,hb⟩ := box_bound h
  apply box_of_bound r hr
  filter_upwards [hb] with i hi x hx
  filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0:V) r by simpa using hx)] with y hy
  exact hi _ (by simpa using hy)

lemma pack_analytic [CompleteSpace E] (h : Pack u p) :
    ∀ᶠ z in box u V, AnalyticAt ℝ (fun y => p (z.1,y)) z.2 := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  have ht : Tendsto (fun z : α × V => (b z.1,z.2)) (box u V) (𝓝 (d,0)) :=
    (hb.comp tendsto_fst).prodMk_nhds tendsto_snd
  filter_upwards [ht.eventually hF.eventually_analyticAt,box_local he] with z hz he
  exact (hz.comp (f := fun y => (b z.1,y)) (analyticAt_const.prod analyticAt_id)).congr
    (EventuallyEq.symm he)

lemma pack_differential [CompleteSpace E] (h : Pack u p) (v : V) :
    Pack u (fun z => fderiv ℝ (fun y => p (z.1,y)) z.2 v) := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  have ht : Tendsto (fun z : α × V => (b z.1,z.2)) (box u V) (𝓝 (d,0)) :=
    (hb.comp tendsto_fst).prodMk_nhds tendsto_snd
  let L := ContinuousLinearMap.apply ℝ E ((0:P),v)
  have hg := ((((pack_param V hb).prod (pack_var u V)).bind ht hF.fderiv).linear L)
  apply hg.congr
  filter_upwards [ht.eventually hF.eventually_analyticAt,box_local he] with z hz he
  have hd := (hz.differentiableAt.hasFDerivAt.comp
    (f := fun y => (b z.1,y)) z.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
  exact (DFunLike.congr_fun (hd.congr_of_eventuallyEq he).fderiv v).symm

variable {r : α × ℝ → ℝ}

def dot (r : α × ℝ → ℝ) (z : α × ℝ) := deriv (fun y => r (z.1,y)) z.2

lemma pack_dot (h : Pack u r) : Pack u (dot r) := pack_differential h 1

lemma Bulk.analytic (h : Bulk u f) :
    ∀ᶠ z in box u V, AnalyticAt ℝ (fun y => f (z.1,y)) z.2 := by
  obtain ⟨k,g,hg,he⟩ := h
  filter_upwards [pack_analytic hg,box_local he] with z hz he
  exact ((analyticAt_const (v := k z.1)).fun_mul hz).congr (EventuallyEq.symm he)

lemma Bulk.dot (h : Bulk u r) : Bulk u (Preparation.dot r) := by
  obtain ⟨k,g,hg,he⟩ := h
  refine ⟨k,_,pack_dot hg,?_⟩
  filter_upwards [pack_analytic hg,box_local he] with z hz he
  exact ((hz.differentiableAt.hasDerivAt.const_mul (k z.1)).congr_of_eventuallyEq he).deriv

end Tame.Preparation
end STLC3
