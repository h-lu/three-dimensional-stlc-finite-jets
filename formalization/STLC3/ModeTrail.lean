/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeCuts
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


def Hit (ν : ℝ) (X : Space) := A.constraint ν X.1 X.2.1 X.2.2 = 0
def residual (ν m : ℝ) (X : Space) :=
  A.b ν X.1^(-m/ν) * A.diff B ν X.1 X.2.1

variable {A B E}

lemma Hit.contact (h : A.Hit ν X) (hb : B.Hit ν X) : A.diff B ν X.1 X.2.1 = 0 := by
  rw [A.diff_eq B ν _ _ X.2.2,h,hb]
  ring

lemma Hit.contact_iff (h : A.Hit ν X) (ha : 0 < A.b ν X.1) :
    A.diff B ν X.1 X.2.1 = 0 ↔ B.Hit ν X := by
  rw [A.diff_eq B ν _ _ X.2.2,h,mul_zero,sub_zero,mul_eq_zero]
  exact or_iff_right ha.ne'

lemma Hit.residual (h : A.Hit ν X) (hb : B.Hit ν X) (m : ℝ) : A.residual B ν m X = 0 := by
  rw [Mode.residual,h.contact hb,mul_zero]

lemma Hit.residual_iff (h : A.Hit ν X) (ha : 0 < A.b ν X.1) :
    A.residual B ν m X = 0 ↔ B.Hit ν X := by
  rw [Mode.residual,mul_eq_zero,or_iff_right (Real.rpow_pos_of_pos ha _).ne',h.contact_iff ha]

structure Trail (M : ι → Mode) (ν m : ℝ) (a : ι) (X Y : Space) : Prop where
  src : (M a).Hit ν X
  dst : (M a).Hit ν Y
  first : 0 < (M a).b ν X.1
  last : 0 < (M a).b ν Y.1
  flat : ∀ b, (M a).force (M b) ν m = 0 →
    (M a).residual (M b) ν m X = (M a).residual (M b) ν m Y
  up : ∀ b, 0 < ((M a).force (M b) ν m).eval X.1 →
    (M a).residual (M b) ν m X < (M a).residual (M b) ν m Y
  down : ∀ b, ((M a).force (M b) ν m).eval Y.1 < 0 →
    (M a).residual (M b) ν m Y < (M a).residual (M b) ν m X

variable (H : Regular M ν m s) (T : Trail M ν m a X Y)
include T

lemma Trail.trans (U : Trail M ν m a Y Z) (H : Regular M ν m s)
    (hx : X.1 ∈ s) (hy : Y.1 ∈ s) (hz : Z.1 ∈ s) : Trail M ν m a X Z := by
  refine ⟨T.src,U.dst,T.first,U.last,fun b h => (T.flat b h).trans (U.flat b h),?_,?_⟩
  · exact fun b h => (T.up b h).trans (U.up b ((H.fr a b).pos hx h hy))
  exact fun b h => (U.down b h).trans (T.down b ((H.fr a b).neg hz h hy))

lemma Trail.transfer (h : (M a).force (M b) ν m = 0) :
    (M b).Hit ν X ↔ (M b).Hit ν Y := by
  rw [← T.src.residual_iff (m := m) T.first,← T.dst.residual_iff (m := m) T.last,T.flat b h]

lemma Trail.rise (h : 0 < ((M a).force (M b) ν m).eval X.1)
    (hb : (M b).Hit ν X) : 0 < (M a).diff (M b) ν Y.1 Y.2.1 := by
  have he := T.up b h
  rw [T.src.residual hb] at he
  exact pos_of_mul_pos_right he (Real.rpow_pos_of_pos T.last _).le

lemma Trail.fall (h : ((M a).force (M b) ν m).eval Y.1 < 0)
    (hb : (M b).Hit ν Y) : 0 < (M a).diff (M b) ν X.1 X.2.1 := by
  have he := T.down b h
  rw [T.dst.residual hb] at he
  exact pos_of_mul_pos_right he (Real.rpow_pos_of_pos T.first _).le

lemma Trail.twice (H : Regular M ν m s) (hx : X.1 ∈ s) (hy : Y.1 ∈ s)
    (hb : (M b).Hit ν X) (hb' : (M b).Hit ν Y) : (M a).force (M b) ν m = 0 := by
  rcases H.fr a b with h|h|h
  · exact h
  · exact ((T.rise (h _ hx) hb).ne (T.dst.contact hb').symm).elim
  exact ((T.fall (h _ hy) hb').ne (T.src.contact hb).symm).elim

end Mode
end FastSector

end STLC3
