/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DrivenChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {a b B A C δ ε : ℝ} {α f g R : ℝ → ℝ} {d : ℕ}


variable {e : ℝ} {Z : ℕ → ℝ → ℝ}

/-- Direct scalar a.e. bounds. The forcing f can vary nonmonotonically;
the two starting levels use exactly the same shift coefficient. -/
structure Raw (Z : ℕ → ℝ → ℝ) (d : ℕ) (α f : ℝ → ℝ) (C e a b : ℝ) : Prop where
  le : a ≤ b
  pos : 0 ≤ C
  nn : 0 ≤ e
  alpha : IntervalIntegrable α volume a b
  an : 0 ≤ᵐ[volume.restrict (Icc a b)] α
  bound : BddAbove ((fun t => |f t|) '' Icc a b)
  regular : ∀ j < d, AbsolutelyContinuousOnInterval (Z j) a b
  stop : Z d = 0
  rate : ∀ j < d, ∀ᵐ t ∂volume.restrict (Icc a b), ∃ y,
    HasDerivAt (Z j) y t ∧ ∀ L : ℝ, (∀ k ≤ j, |Z k t| ≤ L) →
      |y-α t * Z (j+1) t| ≤ C*(L+α t*|f t|+e)

def history (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  sSup ((fun t => |f t|) '' Icc a x)

lemma history_large (hf : BddAbove ((fun t => |f t|) '' Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a y) (hy : y ≤ b) : |f x| ≤ history a f y :=
  le_csSup (hf.mono (image_mono (Icc_subset_Icc le_rfl hy))) ⟨x,hx,rfl⟩

lemma history_select (hab : a ≤ b) : ∃ x ∈ Icc a b, history a f b ≤ 2*|f x| := by
  by_contra! h
  have h₀ := h a (left_mem_Icc.mpr hab)
  have hh : history a f b ≤ history a f b/2 := by
    apply csSup_le ((nonempty_Icc.mpr hab).image _)
    rintro _ ⟨x,hx,rfl⟩
    linarith [h x hx]
  linarith [abs_nonneg (f a)]

lemma Raw.driven (h : Raw Z d α f C e a b) :
    Driven Z d α (history a f) C e a b := by
  refine ⟨h.le,h.pos,h.nn,h.alpha,h.an,?_,?_,h.regular,h.stop,?_⟩
  · intro x hx y hy hxy
    apply csSup_le ((nonempty_Icc.mpr hx.1).image _)
    rintro _ ⟨t,ht,rfl⟩
    exact history_large h.bound ⟨ht.1,ht.2.trans hxy⟩ hy.2
  · intro t ht
    exact (abs_nonneg _).trans (history_large h.bound (right_mem_Icc.mpr ht.1) ht.2)
  intro j hj
  filter_upwards [h.rate _ hj,h.an,ae_restrict_mem measurableSet_Icc] with t ht hn he
  obtain ⟨y,hy,hh⟩ := ht
  refine ⟨y,hy,fun L hl => ?_⟩
  simp only [Real.norm_eq_abs,smul_eq_mul] at hl ⊢
  exact (hh L hl).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (history_large h.bound (right_mem_Icc.mpr he.1) he.2) hn) _) _) h.pos)

lemma ac_reflect (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => f (-x)) (-b) (-a) := by
  have ht := ((IntervalIntegrable.iff_comp_neg (f := deriv f) (a := a) (b := b) (by simp)).mp h.intervalIntegrable_deriv).symm
  have hd := ht.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f b) (-b) (-a) :=
    (contDiff_const (n := 1) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval
  apply (hc.add (hd.const_mul (-1))).congr
  rw [uIcc_of_le (neg_le_neg hab)]
  intro x hx
  have h₁ : -x ≤ b := neg_le.mp hx.1
  have h₂ : a ≤ -x := le_neg.mp hx.2
  have hh : uIcc (-x) b ⊆ uIcc a b := by
    rw [uIcc_of_le hab,uIcc_of_le h₁]
    exact Icc_subset_Icc h₂ le_rfl
  simp only [Pi.add_apply,intervalIntegral.integral_comp_neg,neg_neg,
    (h.mono hh).integral_deriv_eq_sub]
  ring

end IntervalChain
end STLC3
