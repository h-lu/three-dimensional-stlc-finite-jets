/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

lemma reversed_drive (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) (t : ℝ) :
    D.reverse.drive v (-A) (-H) t = D.drive v A H t ∧
    D.reverse.margin v (-A) (-H) t = D.margin v A H t ∧
    D.reverse.skew v (-A) (-H) t = -D.skew v A H t := by
  obtain ⟨ha,hf,hg⟩ := D.reversed_rates v (report (-A) (-H) t)
  have hh : invert (report (-A) (-H) t) = report A H t := by
    simp [report,invert_apply,Singular.height]
  simp only [drive,margin,skew,defect,ha,hf,hg,hh,speed,radial,deriv.neg,Pi.neg_apply,smul_neg]
  exact ⟨by ring,by simp only [report]; ring,by ring⟩

lemma Contest.reverse (h : D.Contest v C A H) :
    D.reverse.Contest v C (-A) (-H) := by
  obtain ⟨a,hh⟩ := h.finite.finite
  obtain ⟨M,hm⟩ := h.ratio
  refine ⟨one.neg h.known,by simpa using! h.zero.neg,⟨one.neg h.finite.known,-a,hh.neg⟩,
    ?_,?_,?_,M,?_⟩
  · simpa only [Pi.neg_apply,abs_neg] using! h.bound
  · filter_upwards [h.forward] with t ht
    rwa [(D.reversed_drive _ _ _ _).1]
  · filter_upwards [h.drop] with t ht
    rwa [(D.reversed_drive _ _ _ _).2.1]
  filter_upwards [hm] with t ht
  rwa [(D.reversed_drive _ _ _ _).2.2,abs_neg,(D.reversed_drive _ _ _ _).1]

lemma AxisLead.reverse (h : D.AxisLead v k c e) : ∃ c' e', D.reverse.AxisLead v k c' e' := by
  let L : Pair →L[ℝ] Pair :=
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let p := ((-1:ℝ)^k) • L (c,e)
  have hn : p ≠ 0 := by
    refine smul_ne_zero (by simp) ?_
    intro he
    change (-c,e) = ((0,0):Pair) at he
    simp only [Prod.mk.injEq,neg_eq_zero] at he
    exact h.nonzero (Prod.ext he.1 he.2)
  refine ⟨p.1,p.2,by simp [h.rest],h.pos,?_,hn⟩
  obtain ⟨g,hg,hg₀,he⟩ := h.leading
  have ha : AnalyticAt ℝ (fun x : ℝ => -x) 0 := analyticAt_id.neg
  refine ⟨fun x => ((-1:ℝ)^k) • L (g (-x)),analyticAt_const.fun_smul
    ((L.analyticAt _).comp (hg.comp_of_eq ha (neg_zero))),?_,?_⟩
  · simp only [neg_zero,hg₀]
    rfl
  have ht : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using! ha.continuousAt.tendsto
  filter_upwards [ht.eventually he] with x he
  have hh : D.reverse.pair v (x,0) = L (D.pair v (-x,0)) := by
    obtain ⟨_,hf,hg⟩ := D.reversed_rates v (x,0)
    rw [show invert (x,0) = (-x,0) by simp [invert_apply,Prod.zero_eq_mk]] at hf hg
    exact Prod.ext hf hg
  rw [hh,he,map_smul,neg_eq_neg_one_mul x,mul_pow,mul_comm,smul_smul]

end Channel
end MonotoneChart
end STLC3
