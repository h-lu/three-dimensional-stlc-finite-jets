/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

namespace Active
variable (h : D.Active C i M T)
include h


lemma horizontal_direct (hh : D.HClass V i) :
    Direct C.ε (fun r => (D.spot r).x) := by
  obtain ⟨hs,hv⟩ := h.horizontal_speed hh
  apply h.radial.direct (N := D.time * scalar tiny (C.U i))
    (fun _ hu => (hv _ hu).mul_left _)
  rw [mul_left_comm]
  exact mul_pos h.positive (scalar_pos.mpr hs)

lemma vertical_direct (hv : D.VClass V i k) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : (D.spot u).Low M) : Direct (-C.ε) (fun r => (D.spot r).y) := by
  obtain ⟨hs,he⟩ := h.vertical_speed hv hu hl
  apply h.lateral.direct (N := D.time * (scalar tiny (C.side i k)*(D.spot u).x^k))
    (fun _ hr => (he _ hu _ hr).1.mul_left _)
  rw [mul_left_comm,← mul_assoc (scalar tiny _)]
  exact mul_pos h.positive (mul_pos (scalar_pos.mpr hs) (pow_pos (h.basic _ hu).xp _))

lemma vertical_climb (hv : D.VClass V i k) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : (D.spot u).Low M) (hr : r ∈ Icc (0:ℝ) 1) (hw : v ∈ Icc (0:ℝ) 1) :
    (D.spot r).z - (D.spot v).z ≲ₐ (D.spot r).y - (D.spot v).y := by
  have he := (h.vertical_speed hv hu hl).2 u hu
  have hh := h.lateral.proportional h.climb (u := v) (v := r)
    (N := D.time * (scalar tiny (C.side i k)*(D.spot u).x^k))
  simp only [arc_y,arc_z] at hh
  exact hh (fun _ ht => (he _ ht).1.mul_left _) (fun _ ht =>
    ((he _ ht).2.trans (scalar_factor (C.side_lead (h.point _ hu).ready hv.1).1 _).2).mul_left _) hw hr

lemma vertical_low (hv : D.VClass V i k) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : (D.spot u).Low M) (hr : r ∈ Icc (0:ℝ) 1) (he : 0 ≤ -C.ε*(r-u)) :
    (D.spot r).Low M := by
  have hy := (h.vertical_direct hv hu hl).mono (neg_ne_zero.mpr C.ε_ne) hu hr he
  have hh := below (h.basic _ hu).yp.le hy
  exact SmallTail.step hl ((h.vertical_climb hv hu hl hr hu).trans ((same _).sub hh)) hh

lemma vertical_time (hv : D.VClass V i k) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : (D.spot u).Low M) (hr : r ∈ Icc (0:ℝ) 1) :
    (D.spot 1).y - (D.spot 0).y ∼ₐ D.time*(scalar tiny (C.side i k)*(D.spot r).x^k) :=
  h.lateral.advance fun _ hw => ((h.vertical_speed hv hu hl).2 _ hr _ hw).1.mul_left _

end Active
end Leg
end FastSector

end STLC3
