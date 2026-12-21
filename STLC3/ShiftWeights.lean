/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalClock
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

def weight (A : ℝ) (Z : ℕ → ι → ℝ) (j : ℕ) (x : ι) := A^j * Z j x

lemma Link.scale (hf : Link t f g B) (ha : 0 < A) (i : ℕ) :
    Link (fun x => t x/A) (fun x => A^i*f x) (fun x => A^(i+1)*g x) (A^i*B) := by
  have h₁ : 0 < A^i := pow_pos ha _
  have h₂ : 0 < A^(i+1) := pow_pos ha _
  have e (x y l : ℝ) :
      (y/A-x/A)*l = A^i*((y-x)*(l/A^(i+1))) := by
    rw [pow_succ]
    field_simp
  constructor
  · intro u v h l hl
    have hh := hf.lower u v h (l/A^(i+1)) (fun x hx =>
      (div_le_iff₀' h₂).mpr (hl x hx))
    rw [e,← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left hh h₁.le
  intro u v h l hl
  have hh := hf.upper u v h (l/A^(i+1)) (fun x hx =>
    (le_div_iff₀' h₂).mpr (hl x hx))
  rw [e,← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left hh h₁.le

omit [LinearOrder ι] in
lemma weight_bound (h : ∃ N, Bound Z d N) (A : ℝ) :
    ∃ N, Bound (weight A Z) d N := by
  obtain ⟨N,hN⟩ := h
  refine ⟨(max |A| 1)^d * |N|,fun i hi x => ?_⟩
  rw [weight,abs_mul,abs_pow]
  have h₁ : 1 ≤ max |A| 1 := le_max_right _ _
  have h₂ : |Z i x| ≤ |N| := (hN _ hi x).trans (le_abs_self _)
  have h₃ := (pow_le_pow_left₀ (abs_nonneg A) (le_max_left |A| (1:ℝ)) i).trans
    (pow_le_pow_right₀ h₁ hi.le)
  exact mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity)

omit [LinearOrder ι] in
/-- An error involving all earlier unweighted members after multiplication
by the weight of the current member. No inverse powers of A remain. -/
lemma lower_weight (ha : 0 < A) (hc : 1 ≤ C) (he : A ≤ C)
    (hb : Bound (weight A Z) d N) (hi : i < d) (hk : k ≤ i) (x : ι) :
    A^i * |Z k x| ≤ C^d * N := by
  have h : A^(i-k) ≤ C^d :=
    (pow_le_pow_left₀ ha.le he _).trans (pow_le_pow_right₀ hc (by omega))
  have h' := hb k (by omega) x
  rw [weight,abs_mul,abs_of_pos (pow_pos ha k)] at h'
  calc
    _ = A^(i-k) * (A^k*|Z k x|) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk]
    _ ≤ _ := mul_le_mul h h' (by positivity) (by positivity)


/-- Integrated triangular error. A finite sum over earlier levels
can be bounded by their common bound times the number of levels. -/
structure Triangular (t : ι → ℝ) (Z : ℕ → ι → ℝ) (d : ℕ) (ε B : ℝ) : Prop where
  bounded : ∃ N, Bound Z d N
  last : Z d = 0
  link : ∀ i < d, ∀ L : ℝ, 0 ≤ L → (∀ k ≤ i, ∀ x, |Z k x| ≤ L) →
    Link t (Z i) (Z (i+1)) (ε*L+B)

lemma Triangular.scaled (h : Triangular t Z d ε B) (ha : 0 < A) (hc : 1 ≤ C) (he : A ≤ C)
    (hb : 0 ≤ B) (hh : ε*C^d ≤ δ) :
    Chain (fun x => t x/A) (weight A Z) d (δ*size (weight A Z) d+C^d*B) := by
  have hC : 0 < C := by linarith
  obtain ⟨hn,hu⟩ := bounded_size (weight_bound h.bounded A)
  refine ⟨?_,funext fun x => by simp [weight,h.last]⟩
  intro i hi
  have hg := h.link i hi (C^d * size (weight A Z) d / A^i) (by positivity)
    (fun k hk x => (le_div_iff₀' (pow_pos ha i)).mpr (lower_weight ha hc he hu hi hk x))
  apply (hg.scale ha i).weaken
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ (pow_pos ha i).ne',
    ← mul_assoc]
  have h₁ : A^i ≤ C^d :=
    (pow_le_pow_left₀ ha.le he _).trans (pow_le_pow_right₀ hc hi.le)
  exact add_le_add (mul_le_mul_of_nonneg_right hh hn) (mul_le_mul_of_nonneg_right h₁ hb)

end IntervalChain
end STLC3
