/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
  {l : ℝ} {x : Plane} {L : Plane →L[ℝ] ℝ} {s : State × ℝ} {w u v : Plan m}
  {i : Label m × ℝ} {t : ℝ}

namespace Plan

def Idle (u : Plan m) : Prop := ∀ a ∈ u, a.2 = 0

@[simp] lemma idle_nil : Idle ([] : Plan m) := by simp [Idle]

@[simp] lemma idle_cons {p : (Label m × ℝ) × ℝ} : Idle (p :: w) ↔ p.2 = 0 ∧ w.Idle := by
  simp [Idle]

@[simp] lemma idle_append : Idle (u ++ v) ↔ u.Idle ∧ v.Idle := by
  simp [Idle,or_imp,forall_and]

lemma Idle.finish {B : X.Region} {δ : ℝ} {a : State} (h : u.Idle)
    (hc : System.Chart B δ) (ha : ‖a‖ ≤ δ) : u.finish X a = a := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨hp,hu⟩ := idle_cons.mp h
    rw [finish_cons,hp,hc.zero p.1.1 ha,ih hu]

lemma Idle.pull {B : X.Region} {δ : ℝ} {a : State} (h : u.Idle)
    (hc : System.Chart B δ) (ha : ‖a‖ < δ) (p : Axis) : u.pull X p a = p := by
  have he : u.finish X =ᶠ[𝓝 a] id := by
    filter_upwards [isOpen_ball.mem_nhds (show a ∈ ball 0 δ by simpa)] with y hy
    exact h.finish hc (by simpa using (show dist y 0 < δ from hy).le)
  unfold Plan.pull
  rw [he.fderiv_eq,fderiv_id]
  rfl

/-- Value of the costate on a letter at the cut between prefix w and suffix v. -/
def atCut (X : System m) (p : Axis) (a : State) (w v : Plan m) (j : Label m) :=
  v.pull X p (w.finish X a) (X.vertex j (w.finish X a))

lemma atCut_idle {B : X.Region} {δ : ℝ} {a : State} (hu : u.Idle)
    (h : Fits (w ++ (u ++ v)) B δ a) (ha : ‖w.finish X a‖ < δ) (p : Axis) (j : Label m) :
    atCut X p a w (u ++ v) j = atCut X p a (w ++ u) v j := by
  unfold atCut
  rw [h.rest.pull_append,hu.pull h.chart ha,finish_append,hu.finish h.chart ha.le]

end Plan

namespace PriceData.Optimal
open Plan

lemma interior (h : D.Optimal F b l x s (w ++ v)) (ht : Plan.time (w ++ v) < D.T) :
    ‖w.finish X s.1‖ < D.δ := by
  have hp := (pos_append.mp h.pos).2.time_nonneg
  rw [time_append] at ht
  have hm := mul_lt_mul_of_pos_left ((le_add_of_nonneg_right hp).trans_lt ht) D.B.Mpos
  exact h.fits.first.bound.trans_lt ((add_lt_add_right hm _).trans_le (D.size _ h.source))

lemma at_start (h : D.Optimal F b l x s (w ++ (i,t) :: v))
    (hd : HasFDerivAt (D.value F b l) L x) (ht : Plan.time (w ++ (i,t) :: v) < D.T) :
    -(l*i.2) ≤ atCut X (F.normal L) s.1 w ((i,t) :: v) i.1 ∧
      (0 < t → atCut X (F.normal L) s.1 w ((i,t) :: v) i.1 = -(l*i.2)) := by
  have hn : 0 ≤ t := (pos_cons.mp (pos_append.mp h.pos).2).1
  have hh := h.pairing hd ht (left_mem_Icc.mpr hn)
  dsimp only at hh
  rw [D.chart.zero i.1 h.fits.rest.start,sub_zero] at hh
  exact hh

lemma after_idle (h : D.Optimal F b l x s (w ++ (i,t) :: (u ++ v)))
    (hd : HasFDerivAt (D.value F b l) L x)
    (ht : Plan.time (w ++ (i,t) :: (u ++ v)) < D.T) (hu : u.Idle) :
    -(l*i.2) ≤ atCut X (F.normal L) s.1 (w ++ [(i,t)] ++ u) v i.1 := by
  have he : w ++ (i,t) :: (u ++ v) = w ++ [(i,t)] ++ (u ++ v) := by
    simp only [List.append_assoc,List.singleton_append]
  have hh := h.at_end hd ht
  rw [he] at h ht
  rw [← atCut_idle hu h.fits (h.interior ht)]
  unfold atCut
  rw [finish_append,finish_cons,finish_nil]
  exact hh.1

end PriceData.Optimal
end STLC3
