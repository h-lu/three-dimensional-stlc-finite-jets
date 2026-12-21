/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowSlotBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

variable {o : State}

namespace Reference
variable (H : G.Reference a o M e)
include H

lemma level (i : Fin n) (h : ((G.plain e).slot i).Regular u) (b : κ) (k : ℕ) :
    ((G.plain e).slot i).Level u (G.Y b) 1 k := by
  have hu := h.range.filter_mono tiny_le
  have he := H.coordinates i hu b (k+1)
  have hh := (H.shift i h).level (W := G.sample i u (ad (G.Y e) (G.Y b) (k+1)))
    (x := 1) (H.letter _ hu _).first h.step.weak one_pos
    (by rw [one_mul]; exact he.1)
    (by change _ ≲ₐ 1/(1:Value tiny); rw [one_mul,div_one]; exact he.2)
  refine ⟨?_,?_,H.probe_derivative i hu b _⟩
  · rw [Slot.moved,G.atArc,G.live,G.probe]
    rw [show (G.site e i u).σ = 1 from rfl,one_pow]
    exact hh.1
  rw [Slot.moved,G.atArc,G.live,G.probe]
  rw [show (G.site e i u).σ = 1 from rfl,one_pow]
  exact hh.2

lemma checked (i : Fin n) (m : ℕ) :
    ((G.plain e).slot i).Checked G.Y (fun _ => 1) m := by
  refine ⟨H.parameters i,?_,H.slow.solves i,fun _ => one.const 1,H.slow.field,
    fun u hk hu => H.bounds i (H.regular_at i hk hu),?_,
    fun u hk hu b k => H.level i (H.regular_at i hk hu) b k.val⟩
  · rw [G.span]; exact H.slow.duration i
  intro u _ hu b
  have hv := hu.filter_mono tiny_le
  rw [G.atArc,G.read]
  exact ⟨H.letter _ hv b,(H.coordinates i hv b 1).1,H.column _ hv b⟩

lemma budget : (G.plain e).Budget := by
  intro i
  rw [G.span]
  exact (H.slow.length i).weak.mul_bound ((H.checked i 1).speed_bound
    (fixed_inside (left_mem_Icc.mpr zero_le_one)))

lemma marks : (G.plain e).Marks := by
  refine ⟨⟨e,mem_univ _⟩,?_,fun i h => (h (mem_univ _)).elim⟩
  intro i _
  rw [Portion.speed,Portion.site,Portion.active,G.atArc,G.live]
  exact (H.letter _ (fixed_inside (left_mem_Icc.mpr zero_le_one)) _).first

lemma costly (i j : Fin n) : (G.plain e).costly i j := by
  have hp (k : Fin n) (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) : 0 < (G.plain e).speed k w := by
    rw [Portion.speed,Portion.site,Portion.active,G.atArc,G.live]
    exact H.moving _ (fixed_inside hw)
  unfold Portion.costly Portion.lo Portion.hi
  rcases le_total ((G.plain e).speed i 1) ((G.plain e).speed j 0) with he|he
  · left
    rw [min_eq_left he,div_self (hp _ _ (right_mem_Icc.mpr zero_le_one)).ne',mul_one]
    exact same 1
  right
  rw [min_eq_right he,div_self (hp _ _ (left_mem_Icc.mpr zero_le_one)).ne',mul_one]
  exact same 1

end Reference
end FlowWord
end Transport
end STLC3
