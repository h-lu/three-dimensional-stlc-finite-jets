/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestScale
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}


def slopeCost (A : Study) (C : ℝ) :=
  (‖A.frame.Z‖+A.price*‖A.frame.P‖)*C*A.frame.invNorm

lemma Range.slope_nonneg (h : A.Range X R C b r) : 0 ≤ A.slopeCost C :=
  mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg h.pos.le
    (norm_nonneg _))) h.coeff.le) A.frame.invNorm_nonneg

lemma gain_diff {x' y' j k : State} (ha : 0 ≤ a) (hj : F.P j = 0) (hk : F.P k = 0) :
    F.gain a x y - F.gain a x' y' ≤ F.Z j - F.Z k +
      (‖F.Z‖+a*‖F.P‖)*(‖(x'-x)-j‖+‖(y'-y)-k‖) := by
  let e := (x'-x-j) - (y'-y-k)
  have he := norm_sub_le (x'-x-j) (y'-y-k)
  have hz := (le_abs_self (F.Z e)).trans ((F.Z.le_opNorm e).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  have hp := (F.P.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have he' : F.P e = (F.P x'-F.P y') - (F.P x-F.P y) := by
    simp only [e,map_sub,hj,hk]; abel
  rw [he'] at hp
  have hd := mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add (F.P x'-F.P y') (F.P x-F.P y)).trans (add_le_add hp le_rfl)) ha
  simp only [e,map_sub] at hz
  unfold Frame.gain
  linarith only [hd,hz]

def residue (A : Study) (t p q z w : ℝ) := A.value t p q z w - (w-z)

lemma Range.change (h : A.Range X R C b r) (ht : t ∈ Icc 0 r)
    (hp : p ∈ Icc 0 r) (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hu : |u| ≤ r) (hv : |v| ≤ r) :
    A.residue t p q z w - A.residue t p q u v ≤
      A.slopeCost C*t*(|u-z|+|v-w|) := by
  unfold residue value
  suffices hh : sSup (A.gains t p q z w) ≤ sSup (A.gains t p q u v) + (u-z) - (v-w) +
      A.slopeCost C*t*(|u-z|+|v-w|) by linarith only [hh]
  apply csSup_le ⟨_,h.toValid.empty ht.1 p q z w⟩
  rintro _ ⟨s,hs,x,y,hx,hy,rfl⟩
  have hs' : s ∈ Icc 0 b := ⟨hs.1,hs.2.trans (ht.2.trans h.le)⟩
  obtain ⟨x',hx',h₁⟩ := h.leftBound.change hs' (h.size hp hz) hx _ (h.size hp hu)
  obtain ⟨y',hy',h₂⟩ := h.rightBound.change hs' (h.size hq hw) hy _ (h.size hq hv)
  have hl := le_csSup ⟨_,h.upper ht hp hq hu hv⟩ (show A.frame.gain A.price x' y' ∈
    A.gains t p q u v from ⟨s,hs,x',y',hx',hy',rfl⟩)
  let j := A.atRay p u - A.atRay p z
  let k := A.atRay q v - A.atRay q w
  have hj : A.frame.P j = 0 := by simp [j]
  have hk : A.frame.P k = 0 := by simp [k]
  have he := gain_diff (x := x) (y := y) (x' := x') (y' := y') h.pos.le hj hk
  have hh : ‖(x'-x)-j‖+‖(y'-y)-k‖ ≤ C*t*(A.frame.invNorm*(|u-z|+|v-w|)) := by
    refine (add_le_add h₁ h₂).trans ?_
    rw [← mul_add,mul_add A.frame.invNorm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 h.coeff.le)
      (add_le_add (A.at_sub p u z) (A.at_sub q v w)) (by positivity) (mul_nonneg h.coeff.le ht.1)
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ ‖A.frame.Z‖+A.price*‖A.frame.P‖ from
    add_nonneg (norm_nonneg _) (mul_nonneg h.pos.le (norm_nonneg _)))
  rw [show A.frame.Z j = u-z by simp [j],show A.frame.Z k = v-w by simp [k]] at he
  unfold slopeCost
  linarith only [hl,he,h₃]

lemma Range.change_abs (h : A.Range X R C b r) (ht : t ∈ Icc 0 r)
    (hp : p ∈ Icc 0 r) (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hu : |u| ≤ r) (hv : |v| ≤ r) :
    |A.residue t p q z w - A.residue t p q u v| ≤
      A.slopeCost C*t*(|u-z|+|v-w|) := by
  have hh := h.change ht hp hq hu hv hz hw
  rw [abs_sub_comm z,abs_sub_comm w] at hh
  exact abs_le.mpr ⟨by linarith only [hh], h.change ht hp hq hz hw hu hv⟩

end Study
end System
end STLC3
