/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Statement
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

/-- The clock is allowed to pause. In particular the two one-sided
values at a switch can have separate positions with equal time. -/
structure Normal (t : ι → ℝ) : Prop where
  mono : Monotone t
  range : ∀ x, t x ∈ Icc 0 1
  full : ∀ r ∈ Icc (0:ℝ) 1, ∃ x, t x = r

/-- Integrated form of one link of a scalar differential chain.
Only the integral of the absolute error is needed. -/
structure Link (t f g : ι → ℝ) (B : ℝ) : Prop where
  lower : ∀ u v, u ≤ v → ∀ L, (∀ x ∈ Icc u v, L ≤ g x) →
    (t v - t u) * L - B ≤ f v - f u
  upper : ∀ u v, u ≤ v → ∀ L, (∀ x ∈ Icc u v, g x ≤ L) →
    f v - f u ≤ (t v - t u) * L + B

lemma Link.weaken (h : Link t f g B) (hc : B ≤ C) : Link t f g C :=
  ⟨fun u v e L hL => (sub_le_sub_left hc _).trans (h.lower u v e L hL),
    fun u v e L hL => (h.upper u v e L hL).trans (add_le_add_right hc _)⟩

lemma Link.diff (h : Link t f g B) (e : u ≤ v) (hg : ∀ x ∈ Icc u v, |g x| ≤ M) :
    |f v - f u| ≤ (t v - t u) * M + B := by
  have h₁ := h.lower u v e (-M) (fun x hx => (abs_le.mp (hg x hx)).1)
  have h₂ := h.upper u v e M (fun x hx => (abs_le.mp (hg x hx)).2)
  exact abs_le.mpr ⟨by linarith,h₂⟩

lemma Normal.interval (ht : Normal t) (hδ : 0 < δ) (hε : δ ≤ 1/2) (x : ι) :
    ∃ u v, x ∈ Icc u v ∧ t v - t u = δ := by
  obtain ⟨hx,hx'⟩ := ht.range x
  by_cases he : t x ≤ 1/2
  · obtain ⟨y,hy⟩ := ht.full (t x + δ) ⟨by linarith,by linarith⟩
    exact ⟨x,y,⟨le_rfl,le_of_not_gt fun h => by have := ht.mono h.le; linarith⟩,by linarith⟩
  obtain ⟨y,hy⟩ := ht.full (t x - δ) ⟨by linarith,by linarith⟩
  exact ⟨y,x,⟨le_of_not_gt fun h => by have := ht.mono h.le; linarith,le_rfl⟩,by linarith⟩

lemma Link.osc {i₀ : ι} (h : Link t f g B) (ht : Monotone t) (hx : w ∈ Icc u v)
    (hg : ∀ x, |g x| ≤ N) (hn : 0 ≤ N) (hy : i₀ ∈ Icc u v) :
    |f i₀ - f w| ≤ (t v - t u)*N + B := by
  rcases le_total w i₀ with he|he
  · exact (h.diff he (fun x _ => hg x)).trans (by
      gcongr
      · exact ht hy.2
      · exact ht hx.1)
  rw [abs_sub_comm]
  exact (h.diff he (fun x _ => hg x)).trans (by
    gcongr
    · exact ht hx.2
    · exact ht hy.1)


lemma Link.next_bound (hf : Link t f g B) (hg : Link t g h B) (ht : Normal t)
    (hf' : ∀ x, |f x| ≤ M) (hh : ∀ x, |h x| ≤ N) (hn : 0 ≤ N)
    (hδ : 0 < δ) (he : δ ≤ 1/2) (x : ι) :
    δ * |g x| ≤ 2*M + B + δ*(δ*N+B) := by
  obtain ⟨u,v,hx,hu⟩ := ht.interval hδ he x
  have hb : ∀ y ∈ Icc u v, |g y - g x| ≤ δ*N+B := by
    rw [← hu]
    exact fun y hy => hg.osc ht.mono hx hh hn hy
  have h₁ := hf.lower u v (hx.1.trans hx.2) (g x - (δ*N+B)) (by
    intro y hy
    linarith [(abs_le.mp (hb y hy)).1])
  have h₂ := hf.upper u v (hx.1.trans hx.2) (g x + (δ*N+B)) (by
    intro y hy
    linarith [(abs_le.mp (hb y hy)).2])
  rw [hu] at h₁ h₂
  rw [show δ * |g x| = |δ * g x| by rw [abs_mul,abs_of_pos hδ]]
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hf' u)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hf' v)
  apply abs_le.mpr
  constructor <;> linarith

end IntervalChain
end STLC3
