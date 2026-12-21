/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {t f g h : ι → ℝ}
    {B M N A C L K δ ε : ℝ} {u v w : ι} {d i k : ℕ} {Z : ℕ → ι → ℝ}

lemma Link.one_side (hf : Link t f g B) (ht : Normal t) (hL : 0 ≤ L)
    (hu : ∀ x, u ≤ x) (hv : ∀ x, x ≤ v) (h₁ : |f u| ≤ M) (h₂ : |f v| ≤ M)
    (hg : (∀ x, g x ≤ L) ∨ (∀ x, -L ≤ g x)) (x : ι) :
    |f x| ≤ M+L+B := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp h₁
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp h₂
  have h₃ : (t x - t u)*L ≤ L := mul_le_of_le_one_left hL
    (by linarith [(ht.range u).1,(ht.range x).2])
  have h₄ : (t v - t x)*L ≤ L := mul_le_of_le_one_left hL
    (by linarith [(ht.range x).1,(ht.range v).2])
  rcases hg with hg|hg
  · have ha := hf.upper u x (hu x) L (fun y _ => hg y)
    have hb := hf.upper x v (hv x) L (fun y _ => hg y)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ha := hf.lower u x (hu x) (-L) (fun y _ => hg y)
  have hb := hf.lower x v (hv x) (-L) (fun y _ => hg y)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Quantitative second estimate. With bounded endpoint values and
a bound on just one sign of the second member, all levels are bounded. -/
theorem one_sign (d : ℕ) (hd : 0 < d) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ {ι : Type} [LinearOrder ι] {t : ι → ℝ}
      {Z : ℕ → ι → ℝ} {B M L : ℝ} {u v : ι}, Normal t → 0 ≤ B → 0 ≤ M → 0 ≤ L →
      (∃ N, Bound Z d N) → Chain t Z d (δ*size Z d+B) →
      (∀ x, u ≤ x) → (∀ x, x ≤ v) → |Z 0 u| ≤ M → |Z 0 v| ≤ M →
      ((∀ x, Z 1 x ≤ L) ∨ (∀ x, -L ≤ Z 1 x)) → size Z d ≤ C*(M+L+B) := by
  obtain ⟨C,δ,hc,hδ,hm⟩ := maximum d
  have hc' : 0 < C := by linarith
  let e := min δ (1/(2*C))
  have he : 0 < e := lt_min hδ (by positivity)
  refine ⟨4*C,e,by linarith,he,?_⟩
  intro ι _ t Z B M L u v ht hb hm' hl hh hg hu hv h₁ h₂ hz
  obtain ⟨hn,hh'⟩ := bounded_size hh
  have ha := (hg.link 0 hd).one_side ht hl hu hv h₁ h₂ hz
  have h₃ := hg.weaken (add_le_add_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hn) _)
  have hi := hm ht hb (show 0 ≤ M+L+(e*size Z d+B) by positivity) hh h₃ ha
  have hj : C*(e*size Z d) ≤ size Z d/2 := by
    calc
      _ ≤ C*(1/(2*C)*size Z d) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  linarith [mul_nonneg hc'.le hm',mul_nonneg hc'.le hl]

end IntervalChain
end STLC3
