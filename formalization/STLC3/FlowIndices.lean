/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowGroup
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

lemma Radial.index (h : S.Radial V i) (hb : S.Basic) (hw : S.Fits w) :
    V.δ w i = w.x := by
  have hr : S.Role V (i,true) := h
  apply grain_equal
  · exact V.fast_factor w h.1
  exact hw.1.2.trans (hr.factor hb hw).1

lemma Lateral.index (h : S.Lateral V i) (hb : S.Basic) (hw : S.Fits w) :
    V.δ w i + w.x * V.height i = w.y := by
  have hr : S.Role V (i,false) := h
  have ht : S.y/S.x^V.height i ≍ₐ grain^(V.δ w i) := hr.factor hb hw
  apply grain_equal
  · rw [pow_add,pow_mul]
    have hu := (ht.2.mul (hw.1.2.pow (V.height i)))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hb.xp.ne')] at hu
    exact hu.trans hw.2.1
  rw [pow_add,pow_mul]
  have hu := (ht.1.mul (hw.1.1.pow (V.height i)))
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hb.xp.ne')] at hu
  exact hw.2.2.trans hu

lemma Lateral.duration (h : S.Lateral V i) (hb : S.Basic) (hw : S.Fits w) :
    0 < V.δ w i := by
  have hr : S.Role V (i,false) := h
  have ht := (hr.factor hb hw).2.faint (hr.small hb)
  by_contra! he
  rw [View.factor,show V.δ w i = 0 by omega,pow_zero] at ht
  exact ht.not_ge one_ne_zero (same _)

lemma Lateral.slow (h : S.Lateral V i) (hb : S.Basic) (hw : S.Fits w)
    (he : V.δ w i = w.x) : X.vertex i 0 = 0 := by
  by_contra hn
  have hr : S.Role V (i,false) := h
  have ht := (hr.factor hb hw).2.faint ((h.2.2 hn).div (pow_ne_zero _ hb.xp.ne'))
  rw [View.factor,he] at ht
  exact ht.not_ge hb.xp.ne' hw.1.1

lemma Radial.side (h : S.Radial V i) (hb : S.Basic) (hw : S.Fits w)
    (ho : V.order i = some k) (he : V.δ w i + w.x*n = w.y) : n < k := by
  have hm := h.2
  rw [size,ho,AxisChoice.size_some] at hm
  have ht := ((hw.1.2.mul (hw.1.2.pow k)).faint hm).trans hw.2.1
  rw [h.index hb hw] at he
  by_contra! hn
  apply ht.not_ge w.spos.ne'
  unfold PlaneWeight.S PlaneWeight.R
  rw [← pow_mul,← pow_add,← he]
  exact grain_below (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)

end Spot
end FastSector

end STLC3
