/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation
variable {A B : ℝ × ℝ → ℝ} {k : ℕ} {w : ℝ}

def arc (A : ℝ × ℝ → ℝ) (w : ℝ) := along tiny fun s => A (s,w)

structure StripOrder (k : ℕ) (A : ℝ × ℝ → ℝ) : Prop where
  analytic : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ A (0,w)
  bound : ∀ w ∈ Icc (0:ℝ) 1, arc A w ≲ₐ grain^k

namespace StripOrder
variable (h : StripOrder k A)
include h

lemma lead (hw : w ∈ Icc (0:ℝ) 1) :
    Leading k (fun s => A (s,w)) (reduce A k (0,w)) := by
  have ha : AnalyticAt ℝ (fun s => A (s,w)) 0 :=
    (h.analytic _ hw).comp (f := fun s => (s,w)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c,hc⟩ := (grain_order ha (k := k)).mp
    (by rw [mag_real,Dominated.abs_left]; exact h.bound w hw)
  rwa [reduce_term,leading_term hc]

lemma zero_at (hw : w ∈ Icc (0:ℝ) 1) (hk : 0 < k) :
    ∀ᶠ z in 𝓝 ((0:ℝ),w), A (0,z.2) = 0 := by
  have ht : AnalyticAt ℝ (fun u => A (0,u)) w :=
    (h.analytic _ hw).comp (f := fun u => (0,u)) (analyticAt_const.prod analyticAt_id)
  exact continuousAt_snd.eventually (strip_zero ht hw
    (fun _ hu => (h.lead hu).at_zero hk))

omit h in
lemma drop (hh : StripOrder (k+1) A) : StripOrder k (tail A) := by
  refine ⟨fun _ hw => tail_near (hh.analytic _ hw),?_⟩
  intro w hw
  have he : grain * arc (tail A) w = arc A w := by
    apply along_eq.mpr
    exact Eventually.of_forall fun s => (tail_mul A s w).trans (by
      rw [(show A (0,w) = 0 from (hh.lead hw).at_zero (Nat.succ_pos _)),sub_zero])
  apply Dominated.cancel _ grain_pos.ne'
  rw [mul_comm,he,← pow_succ]
  exact hh.bound _ hw

lemma division (hw : w ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),w), z.1^k * reduce A k z = A z := by
  induction k generalizing A with
  | zero => exact Eventually.of_forall fun _ => by rw [pow_zero,one_mul]; rfl
  | succ k ih =>
    filter_upwards [ih h.drop,h.zero_at hw (Nat.succ_pos _)] with z he hz
    rw [reduce_succ,pow_succ',mul_assoc,he,tail_mul A z.1 z.2,hz,sub_zero]

lemma reduced (hw : w ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ (reduce A k) (0,w) :=
  reduce_an (h.analytic w hw) _

lemma limit (hw : w ∈ Icc (0:ℝ) 1) :
    Tendsto (fun s => A (s,w)/s^k) (𝓝[>] 0) (𝓝 (reduce A k (0,w))) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using (h.lead hw).scaled

end StripOrder
end Taylor

end STLC3
