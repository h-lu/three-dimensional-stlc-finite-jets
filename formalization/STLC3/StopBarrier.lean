/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Reserved
public import STLC3.VisitSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

lemma penalty_join {x y z : State} {p : Plane} {e : ℝ}
    (ha : 0 ≤ α) (hb : α ≤ b) (hg : F.gain α z y ≤ 0)
    (ht : F.Z x + b * ‖p-F.P x‖ + (-F.Z y + b * ‖p-F.P y‖) < e) :
    F.gain α z x < e := by
  have hl := (norm_sub_le_norm_sub_add_norm_sub (F.P z) (F.P x) (F.P y)).trans
    (add_le_add le_rfl (F.projected_dist x y p))
  have hh := mul_le_mul_of_nonneg_left hl ha
  have hh' := mul_le_mul_of_nonneg_right hb (add_nonneg (norm_nonneg (p-F.P x))
    (norm_nonneg (p-F.P y)))
  unfold Frame.gain at *
  linarith only [hg,ht,hh,hh']

/-- The gap bounds the gain against the actual terminal point of the
selected word for *every* admissible test, including spliced words. -/
theorem Observation.barrier (o : f.Observation G.left G.right b c s) (hb : α ≤ b)
    {r : State × ℝ} (hr : r ∈ G.left.S) {z : State} (hz : M (G.left.T,r.1,z)) :
    F.gain α z (f.stop s) < f.tolerance s * f.price s := by
  let v := plan i o.multipliers o.durations
  have hw := o.forward.optimal
  have hv := o.backward.optimal
  have hl : v.length ≤ n := by simp [v,plan]
  have hy := G.backward.apply hv.source hv.pos hl hv.time le_rfl
  change N (G.right.T,o.other.1,v.finish Y o.other.1) at hy
  rw [← G.time] at hy
  have hg := G.cut.compare _ hr _ hv.source _ _ hz hy
  have hh := hg.trans (neg_nonpos.mpr (mul_nonneg G.cut.pos.le
    (add_nonneg (G.left.weights r hr) (G.right.weights o.other hv.source))))
  apply penalty_join (p := o.x) G.penalty.le hb hh
  have he := o.gap
  rw [← hw.eq,← hv.eq] at he
  have ht : (f.priced s).finish X (f.start s) = f.stop s := Times.finish
  simp only [Frame.objective,Plan.record,Frame.flip_Z,Frame.flip_P,ht] at he
  have hc := mul_nonneg o.pos.le (hw.pos.time_nonneg.trans hw.time_le_cost)
  have hc' := mul_nonneg o.pos.le (hv.pos.time_nonneg.trans hv.time_le_cost)
  unfold v
  linarith only [he,hc,hc']

namespace Visit
variable (w : f.Visit)

lemma up_length (s : ℝ) : (w.up s).length = n := by simp [up,plan]
lemma down_length (s : ℝ) : (w.down s).length = n := by simp [down,plan]

lemma fitted (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (w.up s).Fits P.B P.δ (f.start (w.base s)) ∧
      (w.down s).Fits P.B P.δ (w.q s) ∧ (w.up s).time ≤ P.T ∧ (w.down s).time ≤ P.T := by
  filter_upwards [w.slice,w.right.eventually h.observe] with s hs ho
  obtain ⟨o⟩ := ho
  have hw := o.forward.optimal
  have ha := hs.fits hw.fits
  have hd := ha.rest
  rw [w.up_eq] at hd
  exact ⟨ha.first,hd,hs.time_le.trans hw.time,hs.rest_le.trans hw.time⟩

lemma fitted_near (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : State, ‖y‖ ≤ P.δ/2 → (w.down s).Fits P.B P.δ y := by
  have ht := (w.down_time h).const_mul P.B.M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (half_pos P.chart.pos),w.fitted h] with s hs hh y hy
  exact ⟨P.chart,hh.2.1.pos,hh.2.1.time,by linarith⟩

end Visit
end Hierarchy.Family
end STLC3
