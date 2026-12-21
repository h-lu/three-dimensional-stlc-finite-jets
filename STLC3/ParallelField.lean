/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FixedDirection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


lemma proportional (hv : T F a v = 0) (hw : T F a w = 0)
    (h : area (Y F) F.Z v w = 0) (hne : v ≠ 0) :
    ∃ c : ℝ, w = c • v := by
  unfold area at h
  have he : ∃ c d : ℝ, c ≠ 0 ∧ c • w = d • v := by
    by_cases hy : Y F v = 0
    · refine ⟨F.Z v,F.Z w,fun hz => hne (eq_zero hv hy hz),?_⟩
      apply sub_eq_zero.mp
      apply eq_zero (F := F) (a := a) <;>
        simp only [map_sub,map_smul,smul_eq_mul,hv,hw] <;> linarith only [h]
    refine ⟨Y F v,Y F w,hy,?_⟩
    apply sub_eq_zero.mp
    apply eq_zero (F := F) (a := a) <;>
      simp only [map_sub,map_smul,smul_eq_mul,hv,hw] <;> linarith only [h]
  obtain ⟨c,d,hc,he⟩ := he
  exact ⟨_,by rw [← inv_smul_smul₀ hc w,he,smul_smul]⟩

lemma parallel_map {B : State →L[ℝ] State} (hv : T F a v = 0) (hw : T F a w = 0)
    (h : area (Y F) F.Z v w = 0) : area (Y F) F.Z (B v) (B w) = 0 := by
  by_cases he : v = 0
  · simp [he,area]
  obtain ⟨c,rfl⟩ := proportional hv hw h he
  simp only [area,map_smul,smul_eq_mul]
  ring

lemma UnitPair.sum_zero (h : UnitPair L V W) : ∀ᶠ q in 𝓝 0, L ((V+W) q) = 0 := by
  filter_upwards [h.pos,h.neg] with q hv hw
  rw [Pi.add_apply,map_add,hv,hw,add_neg_cancel]

lemma UnitPair.lie_sum (h : UnitPair L V W) :
    ∀ᶠ q in 𝓝 0, lie V (V+W) q = lie V W q := by
  filter_upwards [h.first.eventually_analyticAt,h.last.eventually_analyticAt] with q hv hw
  rw [lie,lie,fderiv_add hv.differentiableAt hw.differentiableAt]
  simp only [add_apply,Pi.add_apply,map_add]
  abel

namespace Transit
variable (D : Transit X (T F a) i)

lemma line_deriv (hu : UnitPair (T F a) (eastField X (T F a) i) W)
    (hh : ∀ᶠ q in 𝓝 0, determinant F (eastField X (T F a) i) W q = 0) :
    ∀ᶠ z in 𝓝 (0:Param),
      area (Y F) F.Z (D.drag (eastField X (T F a) i+W) z)
        (deriv (fun t => D.drag (eastField X (T F a) i+W) (z.1,t)) z.2) = 0 := by
  filter_upwards [D.tends.eventually hh,D.tends.eventually hu.det,
    D.tends.eventually hu.sum_zero,D.tends.eventually hu.bracket_zero,
    D.tends.eventually hu.lie_sum,D.transport (hu.first.add hu.last),D.push_back]
    with z hh hd hs hb hl ht hi
  rw [hl] at ht
  have he := parallel_map (B := D.push (D.back z)) hs hb (hd.symm.trans hh)
  rw [← ht,hi] at he
  exact he

end Transit

lemma nonzero_line (hn : Distinct X (T F a)) (hi : 0 < X.speed (T F a) i)
    (hj : X.speed (T F a) j < 0)
    (hh : ∀ᶠ q in 𝓝 0, determinant F (eastField X (T F a) i) (westField X (T F a) j) q = 0) :
    ∃ B : Field, AnalyticAt ℝ B 0 ∧ B 0 ≠ 0 ∧ T F a (B 0) = 0 ∧
      ∀ᶠ q in 𝓝 0, area (Y F) F.Z (joined X (T F a) i j q) (B q) = 0 := by
  obtain ⟨D⟩ := transit_exists hi.ne'
  have hu := unit_pair hi.ne' hj.ne
  let A := joined X (T F a) i j
  have hz : ¬∀ᶠ s in 𝓝 0, D.drag A (0,s) = 0 := by
    intro he
    apply D.different hn hi hj
    filter_upwards [he,Transit.axis_limit.eventually (D.push_drag A)] with t ht hh
    rw [ht,map_zero] at hh
    exact hh.symm
  obtain ⟨B,hb,hb',ht,he⟩ := fixed_direction
    (D.drag_analytic (hu.first.add hu.last)) (D.drag_axis hu.sum_zero)
    (D.line_deriv hu hh) hz
  refine ⟨B,hb,hb',ht,?_⟩
  filter_upwards [he,D.drag_zero (eastField X (T F a) i + westField X (T F a) j)] with q hq he
  rw [he] at hq
  exact hq


end Cut
end System
end STLC3
