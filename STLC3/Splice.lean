/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Delete
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- Concatenate two paths with the specified value at the joining time
taken from the first path. No continuity is required. -/
def splice (s : ℝ) (f g : ℝ → State) (t : ℝ) : State :=
  if t ≤ s then f t else g (t-s)

namespace splice
variable {s t r : ℝ} {f g : ℝ → State}

lemma first (hr : r ∈ Icc 0 s) (f g : ℝ → State) :
    ∫ z in (0:ℝ)..r, splice s f g z = ∫ z in (0:ℝ)..r, f z := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.1]
  exact fun z hz => ite_eq_left (hz.2.trans hr.2)

lemma right (hr : s ≤ r) (f g : ℝ → State) :
    EqOn (fun z => g (z-s)) (splice s f g) (uIoc s r) := by
  rw [uIoc_of_le hr]
  exact fun z hz => (ite_eq_right hz.1.not_ge).symm

lemma right_int (ht : 0 ≤ t) (hg : IntervalIntegrable g volume 0 t) (f : ℝ → State) (s : ℝ) :
    IntervalIntegrable (splice s f g) volume s (s+t) := by
  apply IntervalIntegrable.congr (right (le_add_of_nonneg_right ht) f g)
  simpa only [zero_add,add_comm t s] using hg.comp_sub_right s

lemma left_int (hs : 0 ≤ s) (hf : IntervalIntegrable f volume 0 s) (g : ℝ → State) :
    IntervalIntegrable (splice s f g) volume 0 s := by
  refine IntervalIntegrable.congr ?_ hf
  rw [uIoc_of_le hs]
  exact fun z hz => (ite_eq_left hz.2).symm

lemma integrable (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 s)
    (hg : IntervalIntegrable g volume 0 t) :
    IntervalIntegrable (splice s f g) volume 0 (s+t) :=
  (left_int hs hf g).trans (right_int ht hg f s)

lemma integral (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 s)
    (hg : IntervalIntegrable g volume 0 t) :
    ∫ z in (0:ℝ)..s+t, splice s f g z =
      (∫ z in (0:ℝ)..s, f z) + ∫ z in (0:ℝ)..t, g z := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (left_int hs hf g) (right_int ht hg f s),
    first (right_mem_Icc.mpr hs)]
  congr 1
  have h : ∀ᵐ z ∂volume,
      z ∈ uIoc s (s+t) → splice s f g z = g (z-s) :=
    Eventually.of_forall fun z hz => (right (le_add_of_nonneg_right ht) f g hz).symm
  rw [intervalIntegral.integral_congr_ae h,intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left]

lemma integral_tail (hs : 0 ≤ s) (hr : r ∈ Icc s (s+t)) (hf : IntervalIntegrable f volume 0 s)
    (hg : IntervalIntegrable g volume 0 t) :
    ∫ z in (0:ℝ)..r, splice s f g z =
      (∫ z in (0:ℝ)..s, f z) + ∫ z in (0:ℝ)..r-s, g z := by
  have h : r-s ∈ Icc 0 t := ⟨sub_nonneg.mpr hr.1,by linarith [hr.2]⟩
  have he := integral hs h.1 (f := f) hf (subinterval hg (left_mem_Icc.mpr (h.1.trans h.2)) h)
  rwa [add_sub_cancel] at he

lemma velocity {m : ℕ} (X : System m) (u v : Signal m) (f g : ℝ → State) (s : ℝ) :
    (fun z => X.velocity ((u.join v s) z) (splice s f g z)) =
      splice s (fun z => X.velocity (u z) (f z)) (fun z => X.velocity (v z) (g z)) := by
  funext z
  simp only [Signal.join,splice]
  split <;> rfl

end splice
end STLC3
