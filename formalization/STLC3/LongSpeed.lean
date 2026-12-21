/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LongGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

namespace Fast
variable (h : G.Fast e o)
include h

lemma slow_column (i : Fin n) (hs : G.Y (G.l i) 0 = 0) (hu : Inside u) :
    G.jx i u ≲ₐ G.x i u := by
  have hm : Solid (G.x i 0) := real_solid
    (h.slice i (left_mem_Icc.mpr zero_le_one) G.F.X₁) (h.x_ne i left_in)
  exact h.column_bound i hu _ (hm.trans (h.slow_x i hs left_in hu))
    (fun _ hw => h.slow_x i hs (fixed_inside hw) hu)

end Fast

namespace LongSizes
variable (h : G.Fits (unitsFor G e R S H) o) (hr : R ≪ₐ H)
include h

lemma slow_speed (i : Fin n) (hu : Inside u) (hb : G.Y (G.l i) 0 = 0) :
    (unitsFor G e R S H).speed G i u (G.l i) ≲ₐ R/H := by
  rw [h.speed_eq i hu,slow_unit hb,one_mul]
  have hh : H ≠ 0 := h.upos.ne'
  exact (((h.slow_velocity i hu hb _).trans (h.horizontal.upper _ _ hu)).divisor hh).sub
    (((h.jx i hu).divisor hh).mul_bound (h.slope_bound _ hu _))

include hr

lemma fast_speed (i : Fin n) (hu : Inside u) (hb : G.Y (G.l i) 0 ≠ 0) :
    (unitsFor G e R S H).speed G i u (G.l i) - G.vx i u (G.l i) ≪ₐ 1 := by
  have hh : H ≠ 0 := h.upos.ne'
  rw [h.speed_eq i hu,fast_unit hb]
  change H * _ / H - _ / H * _ - _ ≪ₐ 1
  rw [mul_div_cancel_left₀ _ hh,sub_right_comm,sub_self,zero_sub]
  simpa only [Faint,abs_neg] using
    (((h.jx i hu).faint hr).ratio_small hh).mul_bound (h.slope_bound i hu (G.l i))

lemma limit_speed (i : Fin n) (hu : Inside u) :
    (unitsFor G e R S H).speed G i u (G.l i) -
      scalar tiny (G.F.X₁ (G.Y (G.l i) 0)) ≪ₐ 1 := by
  by_cases hb : G.Y (G.l i) 0 = 0
  · rw [hb,map_zero,show scalar tiny 0 = 0 from rfl,sub_zero]
    exact (slow_speed h i hu hb).faint (hr.ratio_small h.upos.ne')
  exact (fast_speed h hr i hu hb).step (h.vx_limit i hu _)

lemma calibrated : G.Calibrated (unitsFor G e R S H) o := by
  refine ⟨h,?_,?_⟩
  · intro i j u v hu hv he
    have hh := limit_speed h hr i hu
    have hg := limit_speed h hr j hv
    rw [he] at hh
    rw [he]
    exact hh.step hg.reverse
  intro i u hu hs
  have hb : G.Y (G.l i) 0 = 0 := by
    by_contra hf
    have he := fast_speed h hr i hu hf
    have hn : G.vx i u (G.l i) ≪ₐ 1 := by
      simpa only [sub_add_cancel] using he.reverse.add hs
    exact hn.not_ge one_ne_zero (h.fast_velocity i hu hf)
  refine ⟨slow_speed h i hu hb,?_,?_,h.slow_column i hb hu⟩
  · rw [slow_unit hb]
  change S * H/H ≲ₐ G.x i u
  rw [mul_div_cancel_right₀ _ (show H ≠ 0 from h.upos.ne')]
  exact (Fast.fixed_lower h.lateral h.fixed i hu).trans (h.coord_bound i hu _)

end LongSizes

theorem Fast.long_calibrated [Fintype κ] (h : G.Fast e o) (hd : G.SmallDrift o)
    (he : G.Repeated) : ∃ T, G.Calibrated T o := by
  obtain ⟨R,S,hl⟩ := h.long_sizes hd he
  obtain ⟨H,hn,hp,hu,hr,ho,hc⟩ := hl.unit
  exact ⟨_,LongSizes.calibrated (hl.fits hn hp hu hr ho hc) hr⟩

end Transport.FlowWord

end STLC3
