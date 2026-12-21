/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeightedMoment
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

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Turn
variable (w : S.Turn D P₀ i j T M)
include w


lemma passage (he : T ≪ₐ S.mass) : S.mass ≲ₐ P₀.G S := by
  have hm : M*C.l₀ j S ≲ₐ T :=
    w.price.2.mul_bound (w.horizontal.unit w.horizontal.valid w.lateral.member).weak
  have ht : T*C.d₀ i S ≲ₐ T := (same _).mul_bound w.horizontal.small_unit.weak
  have hb := w.mass (left_abs _ _) (ht.trans (right_abs _ _)) (hm.trans (right_abs _ _))
  exact Dominated.abs_right.mp (hb.absorb (Faint.abs_left.mpr he))

lemma sharp (hg : P₀.G S ≲ₐ R) (hm : M*C.l₀ j S ≲ₐ R)
    (hq : S.Q C ≲ₐ R) (he : X.vertex j 0 ≠ 0 → M*C.l₀ j S ≪ₐ R) :
    S.Q C - (scalar tiny (P₀.B j)*P₀.G S + M*C.l₀ j S) ≪ₐ R := by
  rcases w.link with h|h
  · have ht := (w.price.1.mul_right _).trans hm
    have hu := w.horizontal
    have hh := hu.l_residual hu.valid w.lateral.member hq hg
      (hu.l_charge w.lateral.member hq hg ht)
    have ha := hu.side_weight w.lateral.member hq hg ht fun hn =>
      (w.price.1.mul_right _).faint (he hn)
    rw [h] at hh
    convert hh.add ha using 1
    ring
  exact (w.across hg ((h.weak.mul_bound w.horizontal.small_unit.weak).trans
    ((w.passage h).trans hg)) hm).2

lemma bounded (hg : P₀.G S ≲ₐ R) (hm : M*C.l₀ j S ≲ₐ R) : S.Q C ≲ₐ R := by
  by_contra hn
  have he := smaller hn
  have hh := w.sharp (hg.trans he.weak) (hm.trans he.weak) (same _) (fun _ => hm.faint he)
  exact hn (hh.reverse.close.2.trans ((((scalar_size _ _).bounded _).trans hg).add hm))

lemma lower (hn : S.Q C ≤ 0) (hg : P₀.G S ≲ₐ R)
    (he : X.vertex j 0 ≠ 0 → M*C.l₀ j S ≲ₐ R) : S.Q C ≲ₐ R := by
  apply w.bounded hg
  by_contra hh
  have ht := smaller hh
  have hg' := hg.faint ht
  have hu := w.sharp hg'.weak (same _) (w.bounded hg'.weak (same _))
    (fun hs => (hh (he hs)).elim)
  have hy := hu.add (Faint.unit_mul (scalar_size _ (P₀.B j)) hg')
  rw [add_comm (_ * P₀.G S),← sub_sub,sub_add_cancel] at hy
  have hp : 0 < C.l₀ j S := w.horizontal.weight w.horizontal.valid w.lateral.member
  exact hn.not_gt (Equivalent.pos hy (mul_pos w.lateral.pos hp))

end Turn
end Spot
end FastSector

end STLC3
