/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestStudy
import Mathlib.Tactic.Linarith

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

lemma at_bound (A : Study) (p z : ℝ) :
    ‖A.atRay p z‖ ≤ A.frame.invNorm * (|p| *‖A.dir‖+|z|) := by
  simpa only [atRay,norm_smul,Real.norm_eq_abs] using A.frame.norm_point (p • A.dir) z

lemma at_sub (A : Study) (p z w : ℝ) :
    ‖A.atRay p z - A.atRay p w‖ ≤ A.frame.invNorm*|z-w| := by
  simpa using A.frame.coord_bound (A.atRay p z) (A.atRay p w)

/-- Common scales for both directions. The domain for ordinary state
variables is b, and r is a smaller domain in ray coordinates. -/
structure Range (A : Study) (X : System m) (R C b r : ℝ) : Prop extends A.Valid X where
  leftBound : A.left.Bound X A.frame.Z R C b
  rightBound : A.right.Bound X.opposite (-A.frame.Z) R C b
  radius : 0 < r
  le : r ≤ b
  size : ∀ {p z : ℝ}, p ∈ Icc 0 r → |z| ≤ r → ‖A.atRay p z‖ ≤ b

lemma Valid.range (h : A.Valid X) : ∃ R C b r, A.Range X R C b r := by
  obtain ⟨R,C,b,hl,hr⟩ := h.left.common h.right
  let K := A.frame.invNorm*(‖A.dir‖+1)
  have hk : 0 ≤ K := mul_nonneg A.frame.invNorm_nonneg (by positivity)
  let r := min b (b/(1+K))
  have hp : 0 < r := lt_min hl.rad (div_pos hl.rad (by positivity))
  have hh : r*(1+K) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨R,C,b,r,h,hl,hr,hp,min_le_left _ _,?_⟩
  intro p z h₁ h₂
  have hx := A.at_bound p z
  rw [abs_of_nonneg h₁.1] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h₁.2 (norm_nonneg _)) h₂)
    A.frame.invNorm_nonneg).trans ?_)
  unfold K at hh
  linarith only [hh,hp]

namespace Range

lemma coeff (h : A.Range X R C b r) : 0 < C := h.leftBound.pos

lemma flip (h : A.Range X R C b r) : A.flip.Range X.opposite R C b r := by
  refine ⟨h.toValid.flip,h.rightBound,?_,h.radius,h.le,?_⟩
  · rw [flip_height,neg_neg,opposite_opposite]
    exact h.leftBound
  intro p z hp hz
  simpa [Study.atRay,Study.flip] using h.size hp (z := -z) (by simpa using hz)

lemma estimate (h : A.Range X R C b r) (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r)
    (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hu : A.left (t,p,A.atRay p z,x)) (hv : A.right (t,q,A.atRay q w,y)) :
    A.frame.Z y - A.frame.Z x ≤ w-z+2*‖A.frame.Z‖*C*t := by
  have ht' : t ∈ Icc 0 b := ⟨ht.1,ht.2.trans h.le⟩
  have h₁ := (A.frame.Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (h.leftBound.dist ht' (h.size hp hz) hu) (norm_nonneg _))
  have h₂ := (A.frame.Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (h.rightBound.dist ht' (h.size hq hw) hv) (norm_nonneg _))
  rw [Real.norm_eq_abs,map_sub,height,abs_le] at h₁ h₂
  linarith only [h₁.1,h₂.2]

lemma upper (h : A.Range X R C b r) (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r)
    (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r) :
    w-z+2*‖A.frame.Z‖*C*t ∈ upperBounds (A.gains t p q z w) := by
  rintro _ ⟨s,hs,x,y,hx,hy,rfl⟩
  have h₁ := h.estimate ⟨hs.1,hs.2.trans ht.2⟩ hp hq hz hw hx hy
  have hc := h.coeff
  have h₂ := mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ 2*‖A.frame.Z‖*C)
  exact (sub_le_self _ (mul_nonneg h.pos.le (norm_nonneg _))).trans
    (h₁.trans (add_le_add le_rfl h₂))

lemma value_bound (h : A.Range X R C b r) (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r)
    (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r) :
    w-z-A.price*‖p • A.dir - q • A.dir‖ ≤ A.value t p q z w ∧
    A.value t p q z w ≤ w-z+2*‖A.frame.Z‖*C*t := by
  have hh := h.upper ht hp hq hz hw
  have he := h.toValid.empty ht.1 p q z w
  exact ⟨le_csSup ⟨_,hh⟩ he,csSup_le ⟨_,he⟩ hh⟩

lemma witness (h : A.Range X R C b r) (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r)
    (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hd : d < A.value t p q z w) :
    ∃ s ∈ Icc 0 t, ∃ x y, A.left (s,p,A.atRay p z,x) ∧ A.right (s,q,A.atRay q w,y) ∧
      d < A.frame.gain A.price x y := by
  obtain ⟨_,⟨s,hs,x,y,hx,hy,rfl⟩,hh⟩ :=
    (lt_csSup_iff ⟨_,h.upper ht hp hq hz hw⟩ ⟨_,h.toValid.empty ht.1 p q z w⟩).mp hd
  exact ⟨s,hs,x,y,hx,hy,hh⟩

end Range
end Study
end System
end STLC3
