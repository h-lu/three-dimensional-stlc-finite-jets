/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LevelRun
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

lemma arc_x (D : Leg) (u : ℝ) : arc D.x u = (D.spot u).x := rfl
lemma arc_y (D : Leg) (u : ℝ) : arc D.y u = (D.spot u).y := rfl
lemma arc_z (D : Leg) (u : ℝ) : arc D.z u = (D.spot u).z := rfl

namespace Active
variable (h : D.Active C i M T)
include h


lemma fast_short (hv : D.VClass V i k) (hi : X.vertex i 0 ≠ 0)
    (hu : u ∈ Icc (0:ℝ) 1) (hx : ∀ v ∈ Icc (0:ℝ) 1, (D.spot v).x ≲ₐ (D.spot u).x) :
    D.time ≪ₐ (D.spot u).x := by
  have ha := h.point u hu
  have hh := (hv.2 u hu).2 hi
  obtain ⟨_,hy,hz⟩ := ha.vertical_fast hi hv.1 hh
  have he := (ha.vy_main hv.1 hy hz).1
  have ht := h.lateral.speed_small (M := (D.spot u).x*(D.spot u).x^k)
    (fun w hw => ((hv.2 w hw).2 hi).trans ((hx w hw).mul ((hx w hw).pow k))) hu
  have hb := (scalar_factor (C.side_lead ha.ready hv.1).1 _).2.trans he.lower
  exact ((hb.mul_left D.time).faint ht).cancel (pow_ne_zero _ ha.xp.ne')

lemma fast_fixed (hv : D.VClass V i k) (hi : X.vertex i 0 ≠ 0)
    (hu : u ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) : (D.spot u).x ∼ₐ (D.spot r).x := by
  obtain ⟨v,hv',hx⟩ := h.radial.highest
  have ht := h.fast_short hv hi hv' hx
  have hd (z) (hz : z ∈ Icc (0:ℝ) 1) := ht.mul_bound ((h.basic _ hz).vx_bound C i)
  exact (h.radial.small hd hu hr).trans (h.radial.small hd hr hv').close.2

lemma vertical_fixed (hv : D.VClass V i k) (hu : u ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    (D.spot u).x ∼ₐ (D.spot r).x := by
  by_cases hi : X.vertex i 0 = 0
  · exact h.toMotion.slow hi hu hr
  exact h.fast_fixed hv hi hu hr

lemma slow_rates (hi : X.vertex i 0 = 0) (hu : u ∈ Icc (0:ℝ) 1)
    (hs : (D.spot u).size V i ≲ₐ R)
    (hy : (D.spot u).y ≲ₐ R) (hz : (D.spot u).z ≲ₐ R) (hr : r ∈ Icc (0:ℝ) 1) :
    (D.spot r).y - (D.spot u).y ≪ₐ R ∧ (D.spot r).z - (D.spot u).z ≪ₐ R := by
  have hh := h.lateral.coupled (M := R) (u := r) (v := u) h.climb
  simp only [arc_y,arc_z] at hh
  refine hh ?_ hr hu hy hz
  intro v hv
  have he := (AxisChoice.size_bound (V.order i) (h.toMotion.slow hi hv hu).upper).trans hs
  have ht : |(D.spot v).size V i|+(|(D.spot v).y|+|(D.spot v).z|) ≲ₐ
      |R|+(|(D.spot v).y|+|(D.spot v).z|) :=
    (Dominated.abs_left.mpr (he.trans (Dominated.abs_left.mp
      (first (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))))).add
      (last (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  obtain ⟨hf,hg⟩ := (h.basic _ hv).axis_bounds C (h.point _ hv).ready i
  exact ⟨(h.short.bounded _).trans (hf.trans ht),(h.short.bounded _).trans (hg.trans ht)⟩

end Active
end Leg
end FastSector

end STLC3
