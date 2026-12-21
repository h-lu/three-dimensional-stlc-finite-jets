/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentMap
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

/-- A family, after substituting r = s^d, split at a visit to the
opposite half of the section. Only the two pieces together must be
permitted. The second parameter varies one active transverse duration. -/
structure SplitLoop (A : Study) (M : Move) (f : ℝ → ℝ) where
  d : ℕ
  pos : 0 < d
  Q : ℝ → State
  base : ∃ w, Leading d Q w
  ray : ∀ᶠ s in 𝓝[>] (0:ℝ), Q s = A.atRay (s^d) (f (s^d))
  B : SegmentMap
  C : SegmentMap
  left : B.Regular
  right : C.Regular
  cross : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ b : ℝ, b ≤ 0 ∧
    A.frame.P (B (s,0,Q s)) = b • A.dir
  closed : ∀ᶠ s in 𝓝[>] (0:ℝ), C (s,0,B (s,0,Q s)) = Q s
  fast : ∀ a : ℝ, A.frame.P (B.column + C.column) ≠ a • A.dir
  vary : ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ᶠ p in 𝓝 ((s,0,Q s) : ℝ × ℝ × State),
      M.upto (t,p.2.2,C (s,p.2.1,B p))

variable {M : Move}
namespace SplitLoop
variable (D : A.SplitLoop M f) {k : ℕ} {V : State}

def Y (s : ℝ) := D.B (s,0,D.Q s)
def delta (s : ℝ) := D.Y s-D.Q s

lemma analytic : AnalyticAt ℝ D.Q 0 := by
  obtain ⟨_,h⟩ := D.base
  exact h.analytic

lemma zero : D.Q 0 = 0 := by
  obtain ⟨_,h⟩ := D.base
  exact h.at_zero D.pos

lemma analytic_Y : AnalyticAt ℝ D.Y 0 :=
  (show AnalyticAt ℝ D.B ((0:ℝ),(0:ℝ),D.Q 0) by rw [D.zero]; exact D.left.analytic).comp
    (f := fun s => (s,(0:ℝ),D.Q s)) (analyticAt_id.prod (analyticAt_const.prod D.analytic))

lemma zero_Y : D.Y 0 = 0 := by rw [Y,D.zero]; exact D.left.zero

lemma closing : ∀ᶠ s in 𝓝 (0:ℝ), D.C (s,0,D.Y s) = D.Q s := by
  have ha : AnalyticAt ℝ (fun s => D.C (s,0,D.Y s)) 0 :=
    (show AnalyticAt ℝ D.C ((0:ℝ),(0:ℝ),D.Y 0) by rw [D.zero_Y]; exact D.right.analytic).comp
      (f := fun s => (s,(0:ℝ),D.Y s)) (analyticAt_id.prod (analyticAt_const.prod D.analytic_Y))
  exact analytic_identity ha D.analytic isOpen_Ioi (by rw [closure_Ioi]; exact le_rfl)
    (eventually_nhdsWithin_iff.mp D.closed)

lemma projected :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ b : ℝ, s^D.d ≤ b ∧ A.frame.P (D.delta s) = -b • A.dir := by
  filter_upwards [D.cross,D.ray] with s hc he
  obtain ⟨b,hb,hc⟩ := hc
  refine ⟨s^D.d-b,by linarith only [hb],?_⟩
  rw [delta,map_sub,show A.frame.P (D.Y s) = _ from hc,he,A.plane,neg_sub,sub_smul]

lemma nonzero (hd : A.dir ≠ 0) : ¬ ∀ᶠ s in 𝓝 (0:ℝ), D.delta s = 0 := by
  intro he
  obtain ⟨s,⟨b,hb,h⟩,hz,hs⟩ := (D.projected.and
    ((he.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
  rw [hz,map_zero] at h
  exact smul_ne_zero (neg_ne_zero.mpr ((pow_pos (show 0 < s from hs) _).trans_le hb).ne') hd h.symm

lemma order (hd : A.dir ≠ 0) :
    ∃ k V, 0 < k ∧ k ≤ D.d ∧ V ≠ 0 ∧ Leading k D.delta V := by
  obtain ⟨k,V,hv,h⟩ := Leading.exists_of_nonzero (f := D.delta)
    (D.analytic_Y.fun_sub D.analytic) (D.nonzero hd)
  refine ⟨k,V,h.positive hv (by rw [delta,D.zero_Y,D.zero,sub_self]),?_,hv,h⟩
  by_contra! hk
  have ht := (A.frame.P.continuous.continuousAt.tendsto.comp (h.mono hk).scaled).norm
  rw [map_zero,norm_zero] at ht
  obtain ⟨s,⟨b,hb,he⟩,hu,hs⟩ := (D.projected.and
    ((ht.eventually_lt_const (norm_pos_iff.mpr hd)).and eventually_mem_nhdsWithin)).exists
  change ‖A.frame.P ((s^D.d)⁻¹ • D.delta s)‖ < ‖A.dir‖ at hu
  have hp : 0 < s^D.d := pow_pos hs _
  rw [map_smul,he,smul_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_pos (inv_pos.mpr hp),abs_of_pos (hp.trans_le hb)] at hu
  exact hu.not_ge (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv_mul₀ hp).mpr hb))

lemma heads (hk : 0 < k) (hle : k ≤ D.d) (h : Leading k D.delta V) :
    Leading k D.B.origin V ∧ Leading k D.C.origin (-V) := by
  obtain ⟨_,hQ⟩ := D.base
  obtain ⟨w,hw⟩ := hQ.lower hle
  have hy : Leading k D.Y (V+w) := (h.add hw).congr
    (Eventually.of_forall fun s => sub_add_cancel _ _)
  refine ⟨D.left.origin_lead hk hw h,D.right.origin_lead hk hy ?_⟩
  apply h.neg.congr
  filter_upwards [D.closing] with s hs
  rw [hs,delta,neg_sub]

end SplitLoop

end Study
end System
end STLC3
