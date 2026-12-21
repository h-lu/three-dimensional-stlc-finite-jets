/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MiddleCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


lemma Slack.twice (h : Slack x y x) (hx : 0 ≤ x) : x ≤ 2*y := by
  obtain ⟨e,he,hh⟩ := h
  have hb := he.bound 2 hx
  norm_num at hb
  linarith [le_abs_self e]

lemma Slack.discard (h : Slack (x+y) z w) (hy : 0 ≤ y) : Slack x z w :=
  (Slack.of_le (le_add_of_nonneg_right hy) _).trans h

lemma Slack.cancel_right (h : Slack (x+y) (z+y) w) : Slack x z w := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨e,he,by linarith⟩

lemma Slack.abs_error (h : x-y ≪ₐ z) (hy : |y| ≤ w) : Slack |x| w z :=
  ⟨|x-y|,Faint.abs_left.mpr h,by linarith [abs_sub_abs_le_abs_sub x y]⟩

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Charged
variable (h : S.Charged P₀ i true T)
include h

variable {K : ℝ} {d' : Label m}


lemma test_q (hj : (j,false) ∈ P₀.roles) (hy : -a ≤ S.pay (C.vector j))
    (hn : S.Q C ≤ 0 → S.Q C ≲ₐ R)
    (ht : T*S.x ≲ₐ R) (hg : P₀.G S ≲ₐ R) (hp : 0 < a) (hb : T ≲ₐ a) :
    S.Q C ≲ₐ R ∨ |S.Q C| ≤ 2*(a*C.l₀ j S) := by
  by_cases hd : S.Q C ≲ₐ R
  · exact .inl hd
  right
  have hq := lt_of_not_ge (mt hn hd)
  rw [abs_of_pos hq]
  by_contra! hh
  have hi := smaller hd
  have hu : 0 < C.l₀ j S := h.weight h.valid hj
  have hs : T*C.l₀ j S ≲ₐ S.Q C := (hb.mul_right _).trans
    (below (mul_pos hp hu).le (by linarith [mul_pos hp hu]))
  have hv := h.l_residual h.valid hj (same _) (hg.trans hi.weak)
    (h.l_charge hj (same _) (hg.trans hi.weak) hs)
  have hx := h.side_weight hj (same _) (hg.trans hi.weak) hs
    (fun h₀ => ((h.valid.l_radial hj h.toReport h₀).mul_left T).trans (ht.trans hi.weak))
  have hz := (hv.add hx).add (Faint.unit_mul (scalar_size _ (P₀.B j)) (hg.faint hi))
  have hr : S.Q C - (-(C.l₀ j S*S.pay (C.vector j))) ≪ₐ S.Q C := by
    convert hz using 1
    ring
  have hu' : -(C.l₀ j S*S.pay (C.vector j)) ≤ a*C.l₀ j S := by
    have he := mul_le_mul_of_nonneg_left hy hu.le
    linarith
  exact hh.not_ge (((Slack.of_error hr).trans (.of_le hu' _)).twice hq.le)

end Charged
end Spot
end FastSector

end STLC3
