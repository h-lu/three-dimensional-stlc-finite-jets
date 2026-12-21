/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalKernel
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

variable {p q s t : R}

lemma vertical_debit (h : s*(s*x + u)+(s*y+v)*(s*a+b) ≤ w-s*z)
    (hx : 0 ≤ x) (hy : y ≲ₐ x) (ha : a ≪ₐ 1) (hb : b ≪ₐ 1)
    (hu : u ≲ₐ t) (hv : v ≲ₐ t) (hs : s ≪ₐ 1)
    (hd : y*b ≲ₐ t) (hz : z ≲ₐ t) : Slack 0 w t := by
  have hl := (hy.mul_small ha).le
  rw [abs_of_nonneg hx] at hl
  have hp : 0 ≤ x+y*a := by linarith [neg_le_abs (y*a)]
  have hh := mul_nonneg (mul_self_nonneg s) hp
  have he := ((hu.add hd).add hz).mul_small hs
  have hg := hv.mul_small ((hs.mul_bound ha.weak).add hb)
  refine ⟨_,Faint.neg_left.mpr (he.add hg),?_⟩
  linarith

end Scale

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Hinge Param PrefixForm
variable {σ x y M : Value tiny}

lemma Tests.vertical (ht : f.Tests j j' σ x y) (A : f.Scene b α μ R k)
    (hj : f.Live j) (hj' : f.Live j') (e : j < j')
    (hs : σ ≪ₐ 1) (hx : x ≪ₐ 1) (hy : y ≪ₐ 1)
    (hp : f.slotCharge j*x ≲ₐ M) (hq : f.slotCharge j'*y ≲ₐ M)
    (hg : y*f.interim j j' ≲ₐ M) : Slack 0 (x*y*f.twist j j') M := by
  obtain ⟨g⟩ := A.law.rates
  have hu := ht.evaluate A.actual hj hj' e
  rw [g.direct,g.direct,mul_assoc (scalar tiny _),mul_assoc (scalar tiny _)] at hu
  apply vertical_debit hu (f.debit j).1 (f.debit j).2.1 (f.rowLoss_small _)
    ((hx.mul_bound (f.rowFee_bound j)).add (hy.mul_bound (f.rowFee_bound j')))
    (((scalar_size _ _).unit_mul hp).add ((scalar_size _ _).unit_mul hq)) (hp.add hq) hs _ hg
  have hb := (bill_small A.actual j).weak
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact ((((hb.trans (baseCharge_le A.actual j)).mul_right x).trans hp).mul_bound
    (f.rowFee_bound j)).add ((((hb.trans (baseCharge_le A.actual j')).mul_right y).trans hq).mul_bound
      (f.rowFee_bound j'))

end Hierarchy.Family

end STLC3
