/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopObstruction
public import STLC3.CurveOrders
public import STLC3.CurveDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

abbrev SegmentMap := ℝ × ℝ × State → State

namespace SegmentMap

variable {B : SegmentMap} {k : ℕ} {v w : State} {Q : ℝ → State}

/-- The first variable indexes the selected family. The second
changes a single duration and the last is the initial state. -/
structure Regular (B : SegmentMap) : Prop where
  analytic : AnalyticAt ℝ B 0
  base : ∀ᶠ x in 𝓝 (0:State), B (0,0,x) = x

def column (B : SegmentMap) := fderiv ℝ (fun p : ℝ × State => B (0,p)) 0 (1,0)

def origin (B : SegmentMap) (t : ℝ) := B (t,0,0)

lemma Regular.zero (h : B.Regular) : B 0 = 0 := h.base.self_of_nhds

lemma Regular.initial (h : B.Regular) (x : State) :
    fderiv ℝ (fun p : ℝ × State => B (0,p)) 0 (0,x) = x := by
  let f := fun p : ℝ × State => B (0,p)
  have hf : AnalyticAt ℝ f 0 := h.analytic.comp
    (f := fun p : ℝ × State => ((0:ℝ),p)) (analyticAt_const.prod analyticAt_id)
  let L := ContinuousLinearMap.inr ℝ ℝ State
  have hd := (show HasFDerivAt f (fderiv ℝ f 0) (L 0) by
    rw [map_zero]; exact hf.differentiableAt.hasFDerivAt).comp 0 L.hasFDerivAt
  have hi : HasFDerivAt (f ∘ L) (ContinuousLinearMap.id ℝ State) 0 :=
    (hasFDerivAt_id _).congr_of_eventuallyEq h.base
  exact DFunLike.congr_fun (hd.unique hi) x

lemma Regular.expand (h : B.Regular) (a : ℝ) (x : State) :
    fderiv ℝ (fun p : ℝ × State => B (0,p)) 0 (a,x) = a • B.column + x := by
  rw [show (a,x) = a • ((1,0):ℝ × State) + (0,x) by simp, map_add,map_smul,h.initial]
  rfl

lemma Regular.displacement (h : B.Regular) (hk : 0 < k) (hq : Leading k Q w) :
    Leading k (fun t => B (t,0,Q t) - B.origin t) w := by
  obtain ⟨J,hJ,h₀,he⟩ := factor_state h.analytic
  let p := fun t : ℝ => (t,((0:ℝ),Q t),(0:ℝ × State))
  have hp : AnalyticAt ℝ p 0 :=
    analyticAt_id.prod ((analyticAt_const.prod hq.analytic).prod analyticAt_const)
  have hp₀ : p 0 = 0 := by simp [p,hq.at_zero hk]
  have hj : AnalyticAt ℝ (J ∘ p) 0 :=
    (show AnalyticAt ℝ J (p 0) by rwa [hp₀]).comp hp
  have hd := ((Leading.zero k (E := ℝ)).prod hq).clm hj
  rw [Function.comp_apply,hp₀,h₀,h.initial] at hd
  apply hd.congr
  have ht := hp.continuousAt.tendsto
  rw [hp₀] at ht
  filter_upwards [ht.eventually he] with t he
  rw [sub_zero] at he
  exact he.symm

lemma Regular.origin_lead (h : B.Regular) (hk : 0 < k) (hq : Leading k Q w)
    (he : Leading k (fun t => B (t,0,Q t) - Q t) v) :
    Leading k B.origin v := by
  have hh := (he.add hq).sub (h.displacement hk hq)
  rw [add_sub_cancel_right] at hh
  exact hh.congr (Eventually.of_forall fun t => by simp)


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T C U : E → ℝ} {W : E → State}

/-- Jointly rescale the initial point and the duration correction.
The selected parameter is multiplied by an independent scale factor. -/
theorem Regular.rescale (h : B.Regular) (hk : 0 < k) (hv : Leading k B.origin v)
    (ht : AnalyticAt ℝ T 0) (ht₀ : T 0 = 0) (hc : AnalyticAt ℝ C 0)
    (hu : AnalyticAt ℝ U 0) (hw : AnalyticAt ℝ W 0) :
    ∃ Y : E → State, AnalyticAt ℝ Y 0 ∧ ∀ᶠ p in 𝓝 0,
      B (T p*C p,T p^k*U p,T p^k • W p) = T p^k • Y p ∧
      (T p = 0 → Y p = C p^k • v + (U p • B.column + W p)) := by
  obtain ⟨D,hD,hd,he⟩ := factor_state h.analytic
  obtain ⟨b,hb,hb₀,ho⟩ := hv
  let q := fun p => (T p*C p,T p^k • (U p,W p),(0:ℝ × State))
  have hq : AnalyticAt ℝ q 0 :=
    (ht.fun_mul hc).prod (((ht.fun_pow k).fun_smul (hu.prod hw)).prod analyticAt_const)
  have hq₀ (p) (hp : T p = 0) : q p = 0 := by simp [q,hp,zero_pow hk.ne']
  have hD' : AnalyticAt ℝ (D ∘ q) 0 :=
    (show AnalyticAt ℝ D (q 0) by rw [hq₀ 0 ht₀]; exact hD).comp hq
  have hb' : AnalyticAt ℝ (fun p => b (T p*C p)) 0 :=
    (show AnalyticAt ℝ b (T 0*C 0) by rwa [ht₀,zero_mul]).comp (f := fun p => T p*C p)
      (ht.fun_mul hc)
  refine ⟨fun p => C p^k • b (T p*C p) + D (q p) (U p,W p),
    ((hc.fun_pow k).fun_smul hb').fun_add (analytic_eval hD' (hu.prod hw)),?_⟩
  have h₁ := hq.continuousAt.tendsto
  have h₂ := (ht.fun_mul hc).continuousAt.tendsto
  rw [hq₀ 0 ht₀] at h₁
  rw [ht₀,zero_mul] at h₂
  filter_upwards [h₁.eventually he,h₂.eventually ho] with p hp hh
  constructor
  · change B (T p*C p,T p^k*U p,T p^k • W p) - B.origin (T p*C p) =
      D (q p) (T p^k • (U p,W p) - 0) at hp
    rw [sub_zero,map_smul,hh,mul_pow,mul_smul] at hp
    rw [smul_add,sub_eq_iff_eq_add.mp hp,add_comm]
  · intro hp
    rw [hq₀ p hp,hp,zero_mul,hb₀,hd,h.expand]

end

end SegmentMap
end System
end STLC3
