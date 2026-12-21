/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameDerivative
public import STLC3.SingularHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : F × ℝ → ℝ} {p : E → F} {x d : E → ℝ}

lemma Func.hasDerivAt (h : Func f) (hp : Func p) (hx : Func x) (hd : Func d) :
    Rel (fun z => HasDerivAt (fun y => f (p z,y)) (d z) (x z)) := by
  apply (h.hasFDerivAt hp hx (hd.smul (Func.const (ContinuousLinearMap.id ℝ ℝ)))).congr
  intro a
  rw [hasDerivAt_iff_hasFDerivAt,show (d a) • ContinuousLinearMap.id ℝ ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ (d a) by ext; simp [mul_comm]]

lemma Func.differentiableAt (h : Func f) (hp : Func p) (hx : Func x) :
    Rel (fun z => DifferentiableAt ℝ (fun y => f (p z,y)) (x z)) := by
  apply (h.hasDerivAt (hp.comp Func.fst) (hx.comp Func.fst) Func.snd).ex.congr
  exact fun _ => ⟨fun ⟨_,hd⟩ => hd.differentiableAt,fun hh => ⟨_,hh.hasDerivAt⟩⟩

lemma Func.deriv (h : Func f) (hp : Func p) (hx : Func x) :
    Func (fun z => _root_.deriv (fun y => f (p z,y)) (x z)) := by
  apply Func.of_graph
  have hd := h.hasDerivAt (hp.comp (Func.fst (F := ℝ))) (hx.comp Func.fst) Func.snd
  have hn := (h.differentiableAt hp hx).neg.comp (Func.fst (F := ℝ))
  apply (hd.or (hn.and ((Func.const (0:ℝ)).eq Func.snd))).congr
  intro a
  refine ⟨fun ht => ?_,fun ht => ?_⟩
  · rcases ht with ht|⟨hn,he⟩
    · exact ht.deriv
    exact (deriv_zero_of_not_differentiableAt hn).trans he
  by_cases hh : DifferentiableAt ℝ (fun y => f (p a.1,y)) (x a.1)
  · exact Or.inl (ht ▸ hh.hasDerivAt)
  exact Or.inr ⟨hh,(deriv_zero_of_not_differentiableAt hh).symm.trans ht⟩

lemma Func.right_analytic (h : Func f) (a : F) (b : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), AnalyticAt ℝ (fun r => f (a,r)) (b+s) := by
  have hk := (h one ((one.tuple_const a).prod
    (one.tuple_scalar (one.add (one.const b) identity)))).scalar
  filter_upwards [regular.scalar hk] with s hs
  have ht : AnalyticAt ℝ (fun t => t-b) (b+s) := analyticAt_id.fun_sub analyticAt_const
  simpa [Function.comp_def] using hs.comp_of_eq ht (by ring)

end Tame
end STLC3
