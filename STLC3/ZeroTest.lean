/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroThread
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

variable {K c : ℝ}

lemma _root_.STLC3.FastSector.Lens.Room.lower (h : C.Room K c)
    (hd : C.speed d ≠ 0) : c < K :=
  lt_of_mul_lt_mul_right (h d d hd) (C.speed_nn _)

lemma Charged.no_later {τ : Bool} (h : S.Charged P i τ T) (hj : (j,true) ∈ P.roles)
    (hk : C.Room K 2) (he : scalar tiny K*T < M) (ht : T ≲ₐ M)
    (hm : S.mass ≲ₐ M*C.d₀ j S) (hg : P.G S ≪ₐ M*C.d₀ j S)
    (hp : S.P C ∼ₐ M*C.d₀ j S)
    (hy : -T/scalar tiny K < S.pay (C.vector j)) : False := by
  have hz := h.other_z hj ht hm (same _)
  have hu := h.d_residual h.valid hj ((S.p_small C).trans hm) hg.weak
    (h.h_minor h.valid hj ((S.q_small C).trans hm) hz) hz
  have hs : (-S.pay (C.vector j))*C.d₀ j S ∼ₐ M*C.d₀ j S := by
    rw [Equivalent]
    have hh := Faint.unit_mul (scalar_size tiny (P.A j)) hg
    convert (hp.error.sub hu).sub hh using 1
    ring
  have hx := hs.cancel (h.weight h.valid hj).ne'
  have hl : 2 ≤ scalar tiny K := scalar_le.mpr (hk.lower (h.valid.speed hj)).le
  have hh : T/scalar tiny K ≤ T := div_le_self h.pos.le (by linarith)
  rw [neg_div] at hy
  have hb := (mul_le_mul_of_nonneg_right hl h.pos.le).trans he.le
  have hn : 0 < M := lt_of_lt_of_le (mul_pos (by norm_num) h.pos) hb
  exact hx.not_double (hx.pos hn) (by linarith)

lemma Turn.flat_price (w : S.Turn D P i j T M) (hg : P.G S ≪ₐ T*C.d₀ i S) :
    S.P C ∼ₐ T*C.d₀ i S ∨ T*C.d₀ i S ≪ₐ M*C.l₀ j S := by
  by_cases he : M*C.l₀ j S ≲ₐ T*C.d₀ i S
  · left
    have hp := (w.across hg.weak (same _) he).1
    rw [add_comm,← sub_sub] at hp
    exact hp.resume (Faint.unit_mul (scalar_size _ _) hg)
  exact .inr (smaller he)

lemma Turn.zero_price (w : S.Turn D P i j T M) (hz : P.key = 0)
    (hm : D.mass ≲ₐ T*C.d₀ i D) : D.P C ∼ₐ T*C.d₀ i D := by
  have hh := w.close.mass (no_size _) hm
  have hd : T*C.d₀ i S ∼ₐ T*C.d₀ i D := (w.close.coord C (i,true)).mul_left _
  have hp := w.horizontal.radial hh (Pattern.zero_cost hz _ _).weak hd.upper
  rw [Pattern.vanish hz,mul_zero,zero_add] at hp
  exact ((w.close.symm.signed C (no_size _) hh).1.step hp).step hd.error

end Spot
end FastSector

end STLC3
