/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnTest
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


theorem debit_bound (ht : x+(y+z)*a ≤ u-v)
    (hz : z ≲ₐ w) (ha : a ≪ₐ 1) (hu : u ≲ₐ w) (hv : v ≪ₐ w)
    (hx : 0 ≤ x-b) (hd : b ≲ₐ w) (he : y ≲ₐ x-b) :
    y ≲ₐ w ∧ Slack x u w := by
  have hh : x-b ≤ (u-v-b-z*a)+ -(y*a) := by linarith
  have hg := (he.trans (below hx hh)).absorb (Faint.neg_left.mpr ((same y).mul_small ha))
  have hb := hg.trans (((hu.sub hv.weak).sub hd).sub (hz.mul_bound ha.weak))
  exact ⟨hb,_,(Faint.neg_left.mpr hv).sub ((hb.add hz).mul_small ha),by linarith⟩
end Scale

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Hinge Param PrefixForm
variable {Y : System m} {P : Depot X} {Q : Depot Y} {c : ℝ} {j' : Fin n}

variable {x y M : Value tiny}

theorem Tests.turn (ht : f.Tests j j' 1 x y)
    (h : f.Realizes P Q b c) (g : f.Rates) (hj : f.Live j) (hj' : f.Live j') (e : j < j')
    (hx : x ≪ₐ 1) (hy : y ≪ₐ 1) (hp : f.slotCharge j*x ≲ₐ M)
    (hq : f.slotCharge j'*y ≲ₐ M)
    (htw : x*y*f.twist j j' ≲ₐ M) (hg : y*f.interim j j' ≪ₐ M) :
    f.bill j ≲ₐ M ∧ Slack (f.hat j +
      (scalar tiny (g.power j)*(f.slotCharge j*x)+scalar tiny (g.power j')*(f.slotCharge j'*y)))
      (x*y*f.twist j j') M := by
  have hh := ht.evaluate h hj hj' e
  simp only [one_mul,g.direct,mul_assoc (scalar tiny _)] at hh
  have hs := (f.rowLoss_small j).add ((hx.mul_bound (f.rowFee_bound j)).add
    (hy.mul_bound (f.rowFee_bound j')))
  have hu := ((scalar_size tiny (g.power j)).unit_mul hp).add
    ((scalar_size tiny (g.power j')).unit_mul hq)
  exact debit_bound hh (hp.add hq) hs htw hg
    (by rw [add_sub_cancel_right]; exact (f.debit j).1) hu
    (by rw [add_sub_cancel_right]; exact (f.debit j).2.1)

end Hierarchy.Family

end STLC3
