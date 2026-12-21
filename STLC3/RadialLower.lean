/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialThread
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

variable {E : Spot} {N : Value tiny}

lemma fast_unit (he : E.Report P₀) (hy : S.y ∼ₐ E.y) (hs : X.vertex j 0 ≠ 0) :
    C.l₀ j S ≪ₐ E.x := by
  rcases le_total S.x E.x with hx|hx
  · exact (w.horizontal.valid.l_radial w.lateral.member w.horizontal.toReport hs).trans
      (below w.horizontal.xp.le hx)
  exact (Pattern.unit_down C w.horizontal.toBasic he.toBasic j
    (below he.xp.le hx) hy.upper).faint (w.horizontal.valid.l_radial w.lateral.member he hs)

lemma q_lower (he : E.Report P₀) (hy : S.y ∼ₐ E.y) (hn : T ≲ₐ N)
    (hg : P₀.G S ≲ₐ P₀.G E)
    (hc : S.HPath E P₀ N ∨ E.HPath S P₀ N)
    (hq : E.Q C ≤ 0) (ha : P₀.G E ≲ₐ R) (ht : N*E.x ≲ₐ R) :
    E.Q C ≲ₐ R := by
  by_contra hx
  have hl := smaller hx
  have hp : E.Q C < 0 := hq.lt_of_ne fun h => hx (h ▸ no_size _)
  have hu : S.y*(N*S.x) ≪ₐ R := by
    rw [mul_left_comm,mul_comm S.y,mul_comm N]
    exact ((w.horizontal.toBasic.small.weak.mul_faint (hy.upper.faint he.narrow)).mul_right _).trans
      (by rw [one_mul]; exact ht.swap)
  have hz : S.RadialScale P₀ N (E.Q C) :=
    ⟨(hg.trans ha).trans hl.weak,.inl ((hg.trans ha).faint hl),hu.trans hl.weak⟩
  have hz' : E.RadialScale P₀ N (E.Q C) :=
    ⟨ha.trans hl.weak,.inl (ha.faint hl),(he.toBasic.thin.bounded _).trans (ht.trans hl.weak)⟩
  have hr : S.Q C ∼ₐ E.Q C := by
    rcases hc with hc|hc
    · exact (hc.carry hz hz' (same _)).reverse
    exact (hc.travel _ hz' hz (same _)).reverse
  exact hx (hr.lower.trans (w.lower (hr.neg hp).le (hg.trans ha) (fun hs =>
    ((w.price.2.trans hn).mul (w.fast_unit he hy hs).weak).trans ht)))

end Turn
end Spot
end FastSector

end STLC3
