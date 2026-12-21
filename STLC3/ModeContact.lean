/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScalarTrail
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


def ratio (ν u : ℝ) := A.U / A.b ν u

lemma slope_swap : A.slope B = -B.slope A := by unfold slope; ring

lemma force_cycle {A B E : Mode} (m : ℝ) (ha : A.Hit ν X)
    (hb : B.Hit ν X) (he : E.Hit ν X) :
    A.b ν X.1 * (B.force E ν m).eval X.1 =
      B.b ν X.1 * (A.force E ν m).eval X.1 - E.b ν X.1 * (A.force B ν m).eval X.1 := by
  unfold Hit at ha hb he
  rw [B.tilt_eq E ν m _ hb he,A.tilt_eq E ν m _ ha he,A.tilt_eq B ν m _ ha hb]
  ring

lemma ratio_lt (ha : 0 < A.b ν u) (hb : 0 < B.b ν u) :
    A.ratio ν u < B.ratio ν u ↔ 0 < A.slope B := by
  rw [ratio,ratio,div_lt_div_iff₀ ha hb,A.slope_eq B ν u,sub_pos]

lemma ratio_eq (ha : 0 < A.b ν u) (hb : 0 < B.b ν u) :
    A.ratio ν u = B.ratio ν u ↔ A.slope B = 0 := by
  rw [ratio,ratio,div_eq_div_iff ha.ne' hb.ne',A.slope_eq B ν u,sub_eq_zero,eq_comm]

namespace Regular
variable (H : Regular M ν m s)
include H

lemma contact_slope (hx : X.1 ∈ s) (ha : (M a).Hit ν X) (hb : (M b).Hit ν X)
    (hf : ((M a).force (M b) ν m).eval X.1 ≠ 0) : (M a).slope (M b) ≠ 0 := by
  intro hs
  have he := ha.contact hb
  rw [diff,hs,zero_mul,zero_add] at he
  have hg := (H.gp a b).zero hx he
  apply hf
  rw [force_eq _ _ _ _ _ X.2.1 X.2.2,hs,hg,ha,hb]
  simp

lemma relay (hx : X.1 ∈ s) (hp : 0 < (M a).b ν X.1)
    (ha : (M a).Hit ν X) (hb : (M b).Hit ν X) (hc : (M c).Hit ν X)
    (he : (M a).force (M b) ν m = 0) (hf : (M a).force (M c) ν m = 0) :
    (M b).force (M c) ν m = 0 := by
  apply (H.fr b c).zero hx
  apply (mul_eq_zero.mp (show (M a).b ν X.1 * _ = 0 from ?_)).resolve_left hp.ne'
  rw [force_cycle m ha hb hc,he,hf]
  simp

end Regular

end Mode
end FastSector

end STLC3
