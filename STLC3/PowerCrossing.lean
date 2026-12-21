/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GraphCrossings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {σ : ℝ}

open STLC3.Crossing Tame
variable {p q p' q' : State → ℝ}

variable {f} {g : ℝ → ℝ}

open RayHeight
variable {d₀ l₀ : ℕ}

def powerRatio (p q : State → ℝ) (d₀ l : ℕ) (x : State) :=
  q x/(root d₀ (p x))^l

def ComparePower (f : Family B D F i X univ K) (s : ℝ) (p q : State → ℝ)
    (d₀ l : ℕ) (σ c : ℝ) :=
  ∀ x y, 0 ≤ x → x < y → y ≤ f.duration s →
    (∀ t ∈ Icc x y, 0 < p (f.walk s t)) →
    0 ≤ σ*(powerRatio p q d₀ l (f.walk s x)-c) →
    0 < σ*(powerRatio p q d₀ l (f.walk s y)-c)

lemma ratio_product {x : State} (hx : 0 < p x) :
    σ*(q x-c*(root d₀ |p x|)^l₀) =
    (σ*(powerRatio p q d₀ l₀ x-c))*(root d₀ (p x))^l₀ := by
  rw [abs_of_pos hx,powerRatio,mul_assoc,sub_mul,div_mul_cancel₀ _
    (pow_ne_zero _ (root_pos _ hx).ne')]

namespace Scene
variable (A : f.Scene b α μ R k)
include A

theorem power_crossing (hp : Level F p) (hq : Level F q) (hn : wedge F p q ≠ 0)
    (hd : 0 < d₀) (l₀ : ℕ) (hσ : ∀ j, f.Live j → f.turnSign j = σ) (hs : σ ≠ 0) (c : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.ComparePower s p q d₀ l₀ (σ*wedge F p q) c := by
  have hg := (Func.const c).mul ((root_func hd).pow l₀)
  filter_upwards [A.graph_rises hp hq hn hg hσ hs] with s h x y hx hxy hy ht h₀
  have h₁ := ht x (left_mem_Icc.mpr hxy.le)
  have h₂ := ht y (right_mem_Icc.mpr hxy.le)
  have hi := h x y hx hxy hy ht
  dsimp only at hi
  rw [ratio_product h₁,ratio_product h₂] at hi
  exact pos_of_mul_pos_left (hi (mul_nonneg h₀ (pow_nonneg (root_pos _ h₁).le _)))
    (pow_pos (root_pos _ h₂) _).le

/-- For all rational powers the same orientation works. The
smallness threshold is inside the quantifiers on the graph. -/
theorem all_powers (hc : f.Common) (hp : Level F p) (hq : Level F q) (hn : wedge F p q ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ d₀ : ℕ, 0 < d₀ → ∀ (l : ℕ) (c : ℝ),
      ∀ᶠ s in 𝓝[>] (0:ℝ), f.ComparePower s p q d₀ l σ c := by
  obtain ⟨σ,hσ,hs⟩ := hc
  have hh : σ ≠ 0 := by rcases hσ with h|h <;> simp [h]
  exact ⟨_,mul_ne_zero hh hn,fun _ hd l => A.power_crossing hp hq hn hd l hs hh⟩

end Scene
end Hierarchy.Family
end STLC3
