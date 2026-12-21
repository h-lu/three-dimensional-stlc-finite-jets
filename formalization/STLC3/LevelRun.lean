/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowPrice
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


lemma horizontal_speed (hh : D.HClass V i) :
    0 < C.ε * C.U i ∧
    ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).vx (C.vector i) ∼ₐ scalar tiny (C.U i) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ha := h.point _ h₀
  exact ⟨ha.horizontal_sign hh.1 (hh.2 _ h₀),fun _ hu =>
    (h.basic _ hu).radix C (ha.plane hh.1)⟩

lemma time_bound (hi : X.vertex i 0 ≠ 0)
    (hx : ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).x ≲ₐ R) : D.time ≲ₐ R := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  exact (h.toMotion.duration ((h.point _ h₀).plane hi)).trans (abs_sum (hx _ h₀) (hx _ h₁))

lemma horizontal_rates (hh : D.HClass V i)
    (hy : ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).y ≲ₐ R) (hu : u ∈ Icc (0:ℝ) 1) :
    D.time*T ≲ₐ R ∧ D.time*(D.spot u).vy (C.vector i) ≪ₐ R ∧
      D.time*(D.spot u).vz (C.vector i) ≪ₐ R := by
  obtain ⟨v,hv,hx⟩ := h.radial.highest
  have ht := h.time_bound hh.1 (R := (D.spot v).x) hx
  have hp := ((ht.mul_right T).trans ((h.point v hv).low_fast hh.1 (hh.2 v hv)).1).trans (hy v hv)
  have hs := (ht.mul (AxisChoice.size_bound (V.order i) (hx _ hu))).faint
    ((hh.2 v hv).trans (hy v hv))
  have ha := h.point _ hu
  obtain ⟨e,he,hz⟩ := (ha.low_fast hh.1 (hh.2 _ hu)).2
  have hb := (h.short.bounded _).trans (hy _ hu)
  have hc : D.time*(D.spot u).z ≪ₐ R := by
    apply (hz.mul_left _).faint
    rw [mul_add]
    exact hb.mul_abs.add (((he.trans ha.price).mul_left _).trans hp).mul_abs
  have hd : D.time*(|(D.spot u).size V i|+(|(D.spot u).y|+|(D.spot u).z|)) ≪ₐ R := by
    rw [mul_add,mul_add]
    exact hs.mul_abs.add (hb.mul_abs.add hc.mul_abs)
  obtain ⟨hf,hg⟩ := ha.toBasic.axis_bounds C ha.ready i
  exact ⟨hp,(hf.mul_left _).faint hd,(hg.mul_left _).faint hd⟩

lemma level (hh : D.HClass V i) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (D.spot u).y ∼ₐ (D.spot v).y ∧
    (D.spot u).z - (D.spot v).z ≪ₐ (D.spot v).y := by
  obtain ⟨w,hw,hy⟩ := h.lateral.highest
  have he (z) (hz : z ∈ Icc (0:ℝ) 1) := (h.horizontal_rates hh (R := (D.spot w).y) hy hz).2
  have hm := (h.lateral.small (fun _ hz => (he _ hz).1) hv hw).close.2
  exact ⟨(h.lateral.small (fun _ hz => (he _ hz).1) hu hv).trans hm,
    (h.climb.small (fun _ hz => (he _ hz).2) hu hv).trans hm⟩

end Active
end Leg
end FastSector

end STLC3
