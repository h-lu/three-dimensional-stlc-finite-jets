/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SourcePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
    {x : Plane} {s r : State × ℝ} {l δ : ℝ} {w u v : Plan m} {a c : State}
    {B : X.Region}

namespace Plan

def pause (w : Plan m) : Plan m := w.map fun p => (p.1,0)

@[simp] lemma layout_pause : w.pause.layout = w.layout := by
  simp [pause,layout,Function.comp_def]

@[simp] lemma positive_pause : w.pause.Positive := by
  induction w with
  | nil => exact pos_nil
  | cons i w ih => exact pos_cons.mpr ⟨le_rfl,ih⟩

@[simp] lemma time_pause : w.pause.time = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [show pause (i::w) = (i.1,0) :: pause w from rfl,time_cons,ih,zero_add]

@[simp] lemma cost_pause : w.pause.cost = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [show pause (i::w) = (i.1,0) :: pause w from rfl,cost_cons,ih,mul_zero,zero_add]

lemma finish_pause (h : System.Chart B δ) (ha : ‖a‖ ≤ δ) : w.pause.finish X a = a := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [show pause (i::w) = (i.1,0) :: pause w from rfl,finish_cons,h.zero i.1.1 ha,ih]

/-- Split at a join or inside one position. The prefix u is run up to
the chosen point. The plan v retains the original layout and replaces
all spent times by zero, reducing the interrupted position if needed. -/
structure Slice (X : System m) (a : State) (w u v : Plan m) : Prop where
  before : u.Positive
  after : v.Positive
  layout : v.layout = w.layout
  subset : u.layout ⊆ w.layout
  length : u.length ≤ w.length
  time : u.time + v.time = w.time
  cost : u.cost + v.cost = w.cost
  finish : v.finish X (u.finish X a) = w.finish X a

namespace Slice

lemma boundary (h : Fits (u ++ v : Plan m) B δ a) :
    Slice X a (u ++ v) u (u.pause ++ v) := by
  obtain ⟨hu,hv⟩ := pos_append.mp h.pos
  exact ⟨hu,by simp [hv],by simp,by simp,by simp,by simp,by simp,by simp [finish_append,finish_pause h.chart h.rest.start]⟩

lemma inside {i : Label m × ℝ} {t d : ℝ} (h : Fits (u ++ (i,t)::v) B δ a)
    (hd : d ∈ Icc 0 t) :
    Slice X a (u ++ (i,t)::v) (u ++ [(i,d)]) (u.pause ++ (i,t-d)::v) := by
  have hp := (pos_cons.mp h.rest.pos).2
  have ht := (le_abs_self t).trans h.rest.duration
  refine ⟨by simp [h.first.pos,hd.1],by simp [hp,sub_nonneg.mpr hd.2],by rw [layout_append,layout_pause,layout_append]; rfl,?_,
    by simp,?_,?_,?_⟩
  · intro k hk
    simp only [Plan.layout,List.map_append,List.map_cons,List.map_nil,List.mem_append,
      List.mem_singleton] at hk ⊢
    exact hk.imp_right (fun he => List.mem_cons.mpr (.inl he))
  · simp only [time_append,time_cons,time_nil,time_pause]; ring
  · simp only [cost_append,cost_cons,cost_nil,cost_pause]; ring
  · have he := h.chart.add i.1 h.rest.start
      (show |d| ≤ δ by rw [abs_of_nonneg hd.1]; exact hd.2.trans ht)
      (show |t-d| ≤ δ by rw [abs_of_nonneg (sub_nonneg.mpr hd.2)]; linarith [hd.1])
    rw [add_sub_cancel] at he
    simp only [finish_append,finish_cons,finish_nil,he]
    have hh : ‖X.evolve (corner_cube i.1) d (u.finish X a)‖ ≤ δ := by
      have hz : Fits [(i,d)] B δ (u.finish X a) := by
        have hv := h.rest
        have ht₁ : Plan.time [(i,d)] ≤ Plan.time ((i,t)::v) := by
          simp only [time_cons,time_nil,add_zero]
          exact hd.2.trans (le_add_of_nonneg_right hp.time_nonneg)
        exact ⟨h.chart,by simp [hd.1],ht₁.trans hv.time,
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht₁ B.Mpos.le)).trans hv.size⟩
      exact hz.bound.trans hz.size
    rw [finish_pause h.chart hh]

lemma time_le (h : Slice X a w u v) : u.time ≤ w.time :=
  (le_add_of_nonneg_right h.after.time_nonneg).trans_eq h.time

lemma rest_le (h : Slice X a w u v) : v.time ≤ w.time :=
  (le_add_of_nonneg_left h.before.time_nonneg).trans_eq h.time

lemma fits (h : Slice X a w u v) (hw : w.Fits B δ a) : Fits (u ++ v) B δ a :=
  ⟨hw.chart,pos_append.mpr ⟨h.before,h.after⟩,by rw [time_append,h.time]; exact hw.time,
    by rw [time_append,h.time]; exact hw.size⟩

end Slice
end Plan
end STLC3
