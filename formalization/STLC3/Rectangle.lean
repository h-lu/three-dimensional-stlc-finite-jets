/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SquareRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Rectangle

theorem vanishes {f : Square → ℂ} (hf : Continuous f)
    (h₀ : ∀ x, 0 ≤ (f (x,0)).re) (h₁ : ∀ y, 0 ≤ (f (1,y)).re)
    (h₂ : ∀ y, (f (0,y)).re ≤ 0) (h₃ : ∀ x, (f (x,1)).re ≤ 0)
    (he : (f (0,0)).im*(f (1,1)).im < 0) :
    ∃ x, f x = 0 := by
  by_contra! hn
  obtain ⟨g,hg,h⟩ := root hf hn
  have hr (x : Square) (hh : 0 ≤ (f x).re) : (g x).re ≠ 0 :=
    re_ne (by rwa [h]) (by rw [h]; exact hn x)
  have hi (x : Square) (hh : (f x).re ≤ 0) : (g x).im ≠ 0 :=
    im_ne (by rwa [h]) (by rw [h]; exact hn x)
  have h₄ : 0 < (g (0,0)).re*(g (1,1)).re :=
    two_edges (fixed_sign (f := fun x => (g (x,0)).re) (by fun_prop) (fun x => hr _ (h₀ x)))
      (fixed_sign (f := fun y => (g (1,y)).re) (by fun_prop) (fun y => hr _ (h₁ y)))
  have h₅ : 0 < (g (0,0)).im*(g (1,1)).im :=
    two_edges (fixed_sign (f := fun y => (g (0,y)).im) (by fun_prop) (fun y => hi _ (h₂ y)))
      (fixed_sign (f := fun x => (g (x,1)).im) (by fun_prop) (fun x => hi _ (h₃ x)))
  rw [← h,← h (1,1),sq,sq,Complex.mul_im,Complex.mul_im] at he
  linarith only [he,mul_pos h₄ h₅]

variable {a b : ℝ} {X Y U V : UnitTime → ℝ}

/-- A crossing of two curves with exchanged vertical order.
No monotonicity or injectivity is needed. -/
theorem intersect (hx : Continuous X) (hy : Continuous Y) (hu : Continuous U) (hv : Continuous V)
    (hx₀ : X 0 = a) (hu₀ : U 0 = a) (hx₁ : X 1 = b) (hu₁ : U 1 = b)
    (hX : ∀ s, X s ∈ Icc a b) (hU : ∀ s, U s ∈ Icc a b)
    (he : (Y 0-V 0)*(Y 1-V 1) < 0) :
    ∃ s t, X s = U t ∧ Y s = V t := by
  let f := fun z : Square => (⟨X z.1-U z.2,Y z.1-V z.2⟩ : ℂ)
  have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
    (((hx.comp continuous_fst).sub (hu.comp continuous_snd)).prodMk
      ((hy.comp continuous_fst).sub (hv.comp continuous_snd)))
  have h₀ (x) : 0 ≤ X x-U 0 := sub_nonneg.mpr (hu₀.le.trans (hX x).1)
  have h₁ (y) : 0 ≤ X 1-U y := sub_nonneg.mpr ((hU y).2.trans hx₁.ge)
  have h₂ (y) : X 0-U y ≤ 0 := sub_nonpos.mpr (hx₀.le.trans (hU y).1)
  have h₃ (x) : X x-U 1 ≤ 0 := sub_nonpos.mpr ((hX x).2.trans hu₁.ge)
  obtain ⟨⟨s,t⟩,h⟩ := vanishes hf h₀ h₁ h₂ h₃ he
  exact ⟨s,t,sub_eq_zero.mp (congrArg Complex.re h),sub_eq_zero.mp (congrArg Complex.im h)⟩

end Rectangle

end STLC3
