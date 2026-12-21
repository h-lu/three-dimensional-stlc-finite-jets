/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotSpeeds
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

namespace Basic
variable (h : S.Basic) (C : Lens V) (hr : AxisChoice.Ready F X)
include h hr

lemma axis_small (i : Label m) (hy : S.y ≪ₐ R) (hz : S.z ≪ₐ R)
    (ht : S.vy (C.vector i) ≪ₐ R) : S.size V i ≪ₐ R := by
  rw [size]
  cases ho : V.order i with
  | none => exact no_cost _
  | some k =>
    rw [AxisChoice.size_some]
    by_contra hn
    have hh := not_not.mp (mt smaller hn)
    have he := h.transverse C hr ho (hy.trans hh) (hz.trans hh)
    exact (ht.trans hh).not_ge (pow_ne_zero _ h.xp.ne')
      ((scalar_factor (C.side_lead hr ho).1 _).2.trans he.lower)

lemma axis_major (i : Label m) (hy : S.y ≲ₐ R) (hz : S.z ≲ₐ R)
    (ht : S.vy (C.vector i) ≲ₐ R) : S.size V i ≲ₐ R := by
  by_contra hn
  have hh := smaller hn
  have he := h.axis_small C hr i (hy.faint hh) (hz.faint hh) (ht.faint hh)
  exact unit_of_ne (x := S.size V i) (fun hc => hn (hc.symm ▸ no_size _)) he

lemma recover (i : Label m) (hy : S.y ≪ₐ S.x^k) (hz : S.z ≪ₐ S.x^k)
    (ht : S.vy (C.vector i) ≍ₐ S.x^k) : V.order i = some k := by
  have hu := h.axis_major C hr i hy.weak hz.weak ht.1
  have hv : S.x^k ≲ₐ S.size V i := by
    have hd := (ht.2.trans (h.axis_bounds C hr i).1).absorb (hy.sum_small hz)
    exact Dominated.abs_right.mp hd
  rw [size] at hu hv
  cases ho : V.order i with
  | none =>
    rw [ho] at hv
    exact (pow_ne_zero _ h.xp.ne' hv.zero).elim
  | some j =>
    rw [ho,AxisChoice.size_some] at hu hv
    rcases lt_trichotomy k j with he|he|he
    · exact ((less_power h.small he).not_ge (pow_ne_zero _ h.xp.ne') hv).elim
    · rw [he]
    exact ((less_power h.small he).not_ge (pow_ne_zero _ h.xp.ne') hu).elim

end Basic
end Spot
end FastSector

end STLC3
