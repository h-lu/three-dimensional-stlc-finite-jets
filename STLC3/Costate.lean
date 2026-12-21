/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Moving
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {B : X.Region} {δ : ℝ}

namespace Plan

/-- Control of prefix and suffix flow domains by the same radius. -/
structure Fits (w : Plan m) (B : X.Region) (δ : ℝ) (a : State) : Prop where
  chart : System.Chart B δ
  pos : w.Positive
  time : w.time ≤ δ
  size : ‖a‖ + B.M*w.time ≤ δ

def pull (w : Plan m) (X : System m) (p : Axis) (a : State) : Axis :=
  p.comp (fderiv ℝ (w.finish X) a)

variable {w v : Plan m} {a : State} {i : Label m × ℝ} {s t : ℝ}
namespace Fits

lemma start (h : w.Fits B δ a) : ‖a‖ ≤ δ :=
  (le_add_of_nonneg_right (mul_nonneg B.Mpos.le h.pos.time_nonneg)).trans h.size

lemma bound (h : w.Fits B δ a) : ‖w.finish X a‖ ≤ ‖a‖ + B.M*w.time :=
  h.chart.run_bound h.pos h.time h.size

lemma first (h : Fits (w ++ v) B δ a) : w.Fits B δ a := by
  obtain ⟨hw,hv⟩ := pos_append.mp h.pos
  have he : w.time ≤ Plan.time (w ++ v : Plan m) := by
    rw [time_append]; exact le_add_of_nonneg_right hv.time_nonneg
  exact ⟨h.chart,hw,he.trans h.time,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he B.Mpos.le)).trans h.size⟩

lemma rest (h : Fits (w ++ v) B δ a) : v.Fits B δ (w.finish X a) := by
  obtain ⟨hw,hv⟩ := pos_append.mp h.pos
  have he : v.time ≤ Plan.time (w ++ v : Plan m) := by
    rw [time_append]; exact le_add_of_nonneg_left hw.time_nonneg
  refine ⟨h.chart,hv,he.trans h.time,?_⟩
  have hs := h.size
  rw [time_append,mul_add] at hs
  linarith [h.first.bound]

lemma tail (h : Fits ((i,t) :: w) B δ a) :
    w.Fits B δ (X.evolve (corner_cube i.1) t a) :=
  rest (w := [(i,t)]) h

lemma duration (h : Fits ((i,t) :: w) B δ a) : |t| ≤ δ := by
  obtain ⟨hp,hw⟩ := pos_cons.mp h.pos
  rw [abs_of_nonneg (show 0 ≤ t from hp)]
  exact (le_add_of_nonneg_right hw.time_nonneg).trans (time_cons.ge.trans h.time)

lemma analytic (h : w.Fits B δ a) : AnalyticAt ℝ (w.finish X) a := by
  induction w generalizing a with
  | nil => exact analyticAt_id
  | cons y w ih =>
    obtain ⟨i,t⟩ := y
    have hh := (h.chart.analytic i.1 h.start h.duration).comp
      (f := fun x : State => (t,x)) (x := a) (analyticAt_const.prod analyticAt_id)
    exact (ih h.tail).comp hh

lemma pull_append (h : Fits (w ++ v) B δ a) (p : Axis) :
    pull (w ++ v) X p a = w.pull X (v.pull X p (w.finish X a)) a := by
  have he := h.rest.analytic.differentiableAt.hasFDerivAt.comp a
    h.first.analytic.differentiableAt.hasFDerivAt
  unfold pull
  rw [show finish (w ++ v) X = v.finish X ∘ w.finish X from funext (fun _ => finish_append),
    he.fderiv]
  rfl

lemma duration_deriv (h : Fits (w ++ (i,t) :: v) B δ a) :
    HasDerivAt (fun r : ℝ => finish (w ++ (i,t+r) :: v) X a)
      (fderiv ℝ (v.finish X) (X.evolve (corner_cube i.1) t (w.finish X a))
        (X.vertex i.1 (X.evolve (corner_cube i.1) t (w.finish X a)))) 0 := by
  have h₁ := (h.chart.deriv i.1 h.rest.start h.rest.duration)
  have h₂ := h₁.scomp_of_eq 0 ((hasDerivAt_id' 0).const_add t) (add_zero t).symm
  rw [one_smul] at h₂
  have h₃ := h.rest.tail.analytic.differentiableAt.hasFDerivAt
  simp only [finish_append,finish_cons]
  exact h₃.comp_hasDerivAt_of_eq 0 h₂ (by simp)


/-- The field at the start of a segment pushes forward to the same
field at its end. This is a differential consequence of signed flow
composition and includes the zero-duration case. -/
lemma preserved (h : Fits [(i,t)] B δ a) (p : Axis) :
    pull [(i,t)] X p a (X.vertex i.1 a) =
      p (X.vertex i.1 (X.evolve (corner_cube i.1) t a)) := by
  have hz : |(0:ℝ)| ≤ δ := by simpa using h.chart.pos.le
  have he := h.chart.zero i.1 h.start
  have h₀ := h.chart.deriv i.1 h.start hz
  rw [he] at h₀
  have h₁ := h.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₀ he.symm
  have h₂ := (h.chart.deriv i.1 h.start h.duration).scomp_of_eq 0
    ((hasDerivAt_id' 0).add_const t) (zero_add t).symm
  rw [one_smul] at h₂
  have h₃ := h₂.congr_of_eventuallyEq (f₁ := fun r =>
    finish [(i,t)] X (X.evolve (corner_cube i.1) r a)) (by
      filter_upwards [closedBall_mem_nhds (0:ℝ) h.chart.pos] with r hr
      have hr' : |r| ≤ δ := by simpa using hr
      exact (h.chart.add i.1 h.start hr' h.duration).symm)
  exact congrArg p (h₁.unique h₃)

/-- The pairing pulled back through the unused part of this segment
and all later positions equals the terminal pairing of this segment. -/
lemma own_segment (h : Fits ((i,t) :: w) B δ a) (p : Axis) (hs : s ∈ Icc 0 t) :
    pull ((i,t-s) :: w) X p (X.evolve (corner_cube i.1) s a)
      (X.vertex i.1 (X.evolve (corner_cube i.1) s a)) =
    w.pull X p (X.evolve (corner_cube i.1) t a)
      (X.vertex i.1 (X.evolve (corner_cube i.1) t a)) := by
  have ht := le_trans hs.2 (le_trans (le_abs_self t) h.duration)
  have hs' : |s| ≤ δ := by rw [abs_of_nonneg hs.1]; exact ht
  have hts : |t-s| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (sub_le_self _ hs.1).trans ((le_abs_self _).trans h.duration)
  have he := h.chart.add i.1 h.start hs' hts
  rw [add_sub_cancel] at he
  have hh : Fits ([(i,s)] ++ [(i,t-s)] ++ w) B δ a := by
    have h₁ := h.size
    have h₂ := h.time
    simp only [time_cons] at h₁ h₂
    refine ⟨h.chart,by simp [hs.1,sub_nonneg.mpr hs.2,(pos_cons.mp h.pos).2],?_,?_⟩ <;>
      simp only [time_append,time_cons,time_nil] <;> linarith
  have hv : Fits ([(i,t-s)] ++ w) B δ (X.evolve (corner_cube i.1) s a) :=
    rest (w := [(i,s)]) hh
  rw [show (i,t-s) :: w = [(i,t-s)] ++ w from rfl,hv.pull_append,hv.first.preserved]
  simp only [finish_cons,finish_nil,← he]

end Fits

@[simp] lemma pull_nil (p : Axis) (X : System m) (a : State) : pull [] X p a = p := by
  unfold pull
  rw [show finish [] X = id from rfl,fderiv_id]
  rfl

end Plan

namespace PriceData

lemma fits (D : PriceData X) {s : State × ℝ} {w : Plan m} (hs : s ∈ D.S) (hp : w.Positive)
    (ht : w.time ≤ D.T) : w.Fits D.B D.δ s.1 :=
  ⟨D.chart,hp,ht.trans D.small,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht D.B.Mpos.le)).trans (D.size s hs)⟩

end PriceData
end STLC3
