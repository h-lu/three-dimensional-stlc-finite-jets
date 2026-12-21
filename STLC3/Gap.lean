/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Price
public import STLC3.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- The small error in the comparison depends on the absolute height
difference. Both signs have to be included. -/
lemma gap_of_bounds {J z a b c e h w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hb : 0 < b) (hc : 0 < c) (ha : a ≤ b/4)
    (he : e ≤ 1/4) (heb : e ≤ b/8) (hec : e ≤ c/4)
    (hl : -z-a*h+c*w-e*(|z|+h+w) ≤ J) (hu : J ≤ e*w) :
    min (b/4) (c/4) * (h+w) ≤ z + b*h := by
  have h₁ : min (b/4) (c/4) * (h+w) ≤ b/4*h + c/4*w := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hh)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hw)
  apply h₁.trans
  have h₂ := mul_le_mul_of_nonneg_right ha hh
  have h₃ := mul_le_mul_of_nonneg_right he (abs_nonneg z)
  have h₄ := mul_le_mul_of_nonneg_right heb hh
  have h₅ := mul_le_mul_of_nonneg_right hec hw
  have h₆ := mul_nonneg hb.le hh
  have h₇ := mul_nonneg hc.le hw
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hl h₃
    linarith
  · rw [abs_of_nonpos h] at hl h₃
    linarith

namespace Frame
variable {m : ℕ} {X : System m} {F : Frame} {b : ℝ≥0} {k l c : ℝ}
  {A : PriceData X} {B : PriceData X.opposite} {x : Plane} {r s : Offer}

def planeDist (F : Frame) (x : Plane) (r s : Offer) :=
  ‖x - F.P r.1.1‖ + ‖x - F.P s.1.1‖

def gap (F : Frame) (A : PriceData X) (B : PriceData X.opposite)
    (b : ℝ≥0) (l : ℝ) (x : Plane) :=
  A.value F b l x + B.value F.flip b l x

/-- The unpriced pairwise inequality of the gap lemma. -/
def Separated (F : Frame) (A : PriceData X) (B : PriceData X.opposite)
    (b : ℝ≥0) (k : ℝ) : Prop :=
  ∀ x, ∀ r ∈ A.candidates, ∀ s ∈ B.candidates,
    k * (F.planeDist x r s + (r.1.2 + s.1.2)) ≤
      F.Z r.1.1 - F.Z s.1.1 + b * F.planeDist x r s

namespace Separated
variable (h : F.Separated A B b k)
include h

theorem gapprice (hr : A.Minimizes F b l x r) (hs : B.Minimizes F.flip b l x s) :
    k * (F.planeDist x r s + (r.1.2 + s.1.2)) + l * (r.2.1 + s.2.1) ≤
      F.gap A B b l x := by
  unfold gap
  rw [← hr.2,← hs.2]
  have he := h x r hr.1 s hs.1
  unfold planeDist at he ⊢
  simp only [objective,flip_Z,flip_P]
  linarith

lemma time_cost (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : A.Minimizes F b l x r)
    (hs : B.Minimizes F.flip b l x s) :
    l * (r.2.2 + s.2.2) ≤ l * (r.2.1 + s.2.1) ∧
    l * (r.2.1 + s.2.1) ≤ F.gap A B b l x ∧
    k * (F.planeDist x r s + (r.1.2 + s.1.2)) ≤ F.gap A B b l x := by
  obtain ⟨hrw,hrt,hrc,_⟩ := A.bounds hr.1
  obtain ⟨hsw,hst,hsc,_⟩ := B.bounds hs.1
  have ht := h.gapprice hr hs
  have hc := add_nonneg (hrt.trans hrc) (hst.trans hsc)
  exact ⟨mul_le_mul_of_nonneg_left (add_le_add hrc hsc) hl,
    (le_add_of_nonneg_left (mul_nonneg hk (add_nonneg (by unfold planeDist; positivity)
      (add_nonneg hrw hsw)))).trans ht,
    (le_add_of_nonneg_right (mul_nonneg hl hc)).trans ht⟩

lemma ordered (hk : 0 ≤ k) (hl : 0 ≤ l) (x : Plane) :
    -B.value F.flip b l x ≤ A.value F b l x := by
  obtain ⟨r,hr⟩ := A.attained F b l x
  obtain ⟨s,hs⟩ := B.attained F.flip b l x
  obtain ⟨h₁,h₂,_⟩ := h.time_cost hk hl hr hs
  have hp := mul_nonneg hl (add_nonneg (A.bounds hr.1).2.1 (B.bounds hs.1).2.1)
  exact neg_le_iff_add_nonneg.mpr (hp.trans (h₁.trans h₂))

lemma zero (hk : 0 ≤ k) (hl : 0 ≤ l) :
    A.value F b l 0 = 0 ∧ B.value F.flip b l 0 = 0 := by
  have h₁ := A.upper F b l 0
  have h₂ := B.upper F.flip b l 0
  rw [norm_zero,mul_zero] at h₁ h₂
  have h₃ := h.ordered hk hl 0
  exact ⟨le_antisymm h₁ ((neg_nonneg.mpr h₂).trans h₃),le_antisymm h₂ (by linarith)⟩

theorem small (hk : 0 ≤ k) (hl : 0 < l) (hg : F.gap A B b l x < c*l)
    (hr : A.Minimizes F b l x r) (hs : B.Minimizes F.flip b l x s) :
    r.2.2 + s.2.2 < c ∧ r.2.1 + s.2.1 < c ∧
      k * (F.planeDist x r s + (r.1.2 + s.1.2)) < c*l := by
  obtain ⟨h₁,h₂,h₃⟩ := h.time_cost hk hl.le hr hs
  rw [mul_comm c l] at hg
  exact ⟨(mul_lt_mul_iff_right₀ hl).mp (h₁.trans_lt (h₂.trans_lt hg)),
    (mul_lt_mul_iff_right₀ hl).mp (h₂.trans_lt hg),by rw [mul_comm c]; exact h₃.trans_lt hg⟩

end Separated

lemma gap_upper (F : Frame) (A : PriceData X) (B : PriceData X.opposite)
    (b : ℝ≥0) (l : ℝ) (x : Plane) : F.gap A B b l x ≤ 2*b*‖x‖ := by
  unfold gap
  linarith [A.upper F b l x,B.upper F.flip b l x]

end Frame
end STLC3
