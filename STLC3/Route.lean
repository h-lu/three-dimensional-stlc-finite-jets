/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Splice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ}

/-- The deviation from the unmodified integral equation evaluated at
a designated state. This permits a jump at either endpoint. -/
def defect (X : System m) (u : Signal m) (p : ℝ → State) (a z : State) (t : ℝ) :=
  z - a - ∫ r in (0:ℝ)..t, X.velocity (u r) (p r)

structure Trace (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (a b : State)
    (T d ε : ℝ) (u : Signal m) (p : ℝ → State) (w : State) : Prop where
  duration : 0 ≤ T
  mass : 0 ≤ d
  error : 0 ≤ ε
  int : IntervalIntegrable (fun r => X.velocity (u r) (p r)) volume 0 T
  height : L w = d
  cone : ‖w‖ ≤ R*d
  finish : ‖X.defect u p a b T - w‖ ≤ ε
  before : ∀ t ∈ Icc 0 T, ‖X.defect u p a (p t) t‖ ≤ R*d+ε
  after : ∀ t ∈ Icc 0 T, ‖X.defect u p a b T - X.defect u p a (p t) t‖ ≤ R*d+ε

/-- Sufficient integral bounds for composing compensated paths. The final
states need not be values of the representative at a jump. -/
def Route (X : System m) (L : State →L[ℝ] ℝ) (R : ℝ) (a b : State) (T d ε : ℝ) :=
  ∃ u p w, X.Trace L R a b T d ε u p w

variable {X : System m} {L : State →L[ℝ] ℝ} {s t d e R ε δ : ℝ}
    {a b c w z : State} {u v : Signal m} {p q : ℝ → State}

namespace Trace

variable (h : X.Trace L R a b s d ε u p w) (h' : X.Trace L R b c t e δ v q z)

include h in
lemma budget : 0 ≤ R*d+ε := add_nonneg ((norm_nonneg _).trans h.cone) h.error

include h in
lemma total : ‖X.defect u p a b s‖ ≤ R*d+ε := by
  have he := norm_sub_le_norm_sub_add_norm_sub (X.defect u p a b s) w 0
  rw [sub_zero,sub_zero] at he
  exact he.trans ((add_le_add h.finish h.cone).trans_eq (add_comm _ _))

include h h' in
lemma splice_end (y : State) :
    X.defect (u.join v s) (splice s p q) a y (s+t) =
      X.defect u p a b s + X.defect v q b y t := by
  unfold defect
  rw [splice.velocity,splice.integral h.duration h'.duration h.int h'.int]
  abel

include h h' in
theorem join : X.Trace L R a c (s+t) (d+e) (ε+δ)
    (u.join v s) (splice s p q) (w+z) := by
  have hbudget : R*(d+e)+(ε+δ) = R*d+ε+(R*e+δ) := by rw [mul_add]; abel
  have hfirst (r) (hr : r ∈ Icc 0 s) :
      X.defect (u.join v s) (splice s p q) a (splice s p q r) r =
        X.defect u p a (p r) r := by
    unfold defect
    rw [splice.velocity,splice.first hr,show splice s p q r = p r from ite_eq_left hr.2]
  have hlast (r) (hr : r ∈ Ioc s (s+t)) :
      X.defect (u.join v s) (splice s p q) a (splice s p q r) r =
        X.defect u p a b s + X.defect v q b (q (r-s)) (r-s) := by
    unfold defect
    rw [splice.velocity,splice.integral_tail h.duration ⟨hr.1.le,hr.2⟩ h.int h'.int,
      show splice s p q r = q (r-s) from ite_eq_right hr.1.not_ge]
    abel
  refine ⟨add_nonneg h.duration h'.duration,add_nonneg h.mass h'.mass,
    add_nonneg h.error h'.error,?_,by rw [map_add,h.height,h'.height],?_,?_,?_,?_⟩
  · rw [splice.velocity]
    exact splice.integrable h.duration h'.duration h.int h'.int
  · rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h.cone h'.cone)
  · rw [h.splice_end h',add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add h.finish h'.finish)
  · intro r hr
    rw [hbudget]
    rcases le_or_gt r s with he|he
    · rw [hfirst r ⟨hr.1,he⟩]
      exact (h.before _ ⟨hr.1,he⟩).trans (le_add_of_nonneg_right h'.budget)
    rw [hlast r ⟨he,hr.2⟩]
    exact (norm_add_le _ _).trans (add_le_add h.total (h'.before _
      ⟨sub_nonneg.mpr he.le,by linarith [hr.2]⟩))
  · intro r hr
    rw [hbudget,h.splice_end h']
    rcases le_or_gt r s with he|he
    · rw [hfirst r ⟨hr.1,he⟩,add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add (h.after _ ⟨hr.1,he⟩) h'.total)
    rw [hlast r ⟨he,hr.2⟩,add_sub_add_left_eq_sub]
    exact (h'.after _ ⟨sub_nonneg.mpr he.le,by linarith [hr.2]⟩).trans
      (le_add_of_nonneg_left h.budget)

end Trace

namespace Route

theorem join (h : X.Route L R a b s d ε) (h' : X.Route L R b c t e δ) :
    X.Route L R a c (s+t) (d+e) (ε+δ) := by
  obtain ⟨_,_,_,h⟩ := h
  obtain ⟨_,_,_,h'⟩ := h'
  exact ⟨_,_,_,h.join h'⟩

theorem compensated (h : X.Route L R 0 0 t d ε) : X.Compensated L R t d ε := by
  obtain ⟨u,p,w,h⟩ := h
  refine ⟨h.duration,h.mass,h.error,u.val,p,w,⟨u.admissible _,h.int,?_⟩,h.height,h.cone,?_⟩
  · simpa only [defect,sub_zero] using h.before
  · simpa only [defect,sub_zero,zero_sub,neg_sub_left,norm_neg,add_comm w] using h.finish

end Route
end System
end STLC3
