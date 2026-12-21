/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y u r : ℝ} {q p : Space} {t : ℕ}

namespace Mode
open Polynomial
variable (A B E : Mode)
variable {s : Set ℝ} {P : Polynomial ℝ} {ι : Type} {M : ι → Mode} {a b c : ι}
variable {X Y Z : Space}

namespace Regular
variable (H : Regular M ν m s)
include H


lemma bridge {e : ι} (hu : u ∈ s) (hx : X.1 ∈ s) (hy : Y.1 ∈ s)
    (h : Trail M ν m b X Y) (k : Trail M ν m c X Y)
    (ha : (M a).Hit ν X) (he : (M e).Hit ν Y)
    (pa : 0 < (M a).b ν X.1) (pe : 0 < (M e).b ν Y.1)
    (left : ((M a).force (M b) ν m).eval X.1 < 0)
    (right : ((M c).force (M e) ν m).eval Y.1 < 0) :
    Ordered ((M a).ratio ν u) ((M b).ratio ν u) ((M c).ratio ν u) ((M e).ratio ν u) := by
  rw [force_swap,Polynomial.eval_neg,neg_lt_zero] at left
  have hm := k.twice H hx hy h.src h.dst
  have he' : ((M b).force (M e) ν m).eval Y.1 < 0 := by
    have ht := force_cycle m k.dst h.dst he
    rw [hm,Polynomial.eval_zero,mul_zero,sub_zero] at ht
    exact neg_of_mul_neg_right (ht.trans_lt (mul_neg_of_pos_of_neg h.last right)) k.last.le
  have h₁ := h.rise left ha
  have h₂ := h.fall he' he
  have hs : (M b).slope (M c) = 0 := by
    have hz : ((M b).triple (M c) (M a) ν).eval X.1 = 0 := by
      rw [triple_eq _ _ _ _ _ X.2.1,h.src.contact ha,h.src.contact k.src]
      ring
    have ht := (M b).triple_eq (M c) (M a) ν Y.1 Y.2.1
    rw [(H.tr b c a).zero hx hz,Polynomial.eval_zero,h.dst.contact k.dst,mul_zero,sub_zero] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_right h₁.ne'
  have qa := H.active hx pa hu
  have qb := H.active hx h.first hu
  have qc := H.active hx k.first hu
  have qe := H.active hy pe hu
  have hq := (ratio_eq _ _ qb qc).mpr hs
  rw [Ordered,← hq]
  rcases H.slope_pair hx hy ha h.src h.dst he left h₁ h₂ with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact .inl ⟨(ratio_lt _ _ qa qb).mpr hs,le_rfl,(ratio_lt _ _ qb qe).mpr ht⟩
  exact .inr ⟨(ratio_lt _ _ qe qb).mpr hs,le_rfl,(ratio_lt _ _ qb qa).mpr ht⟩

end Regular
end Mode
end FastSector

end STLC3
