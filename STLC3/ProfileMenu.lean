/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

namespace Profile
open STLC3.System.Cut

variable {f g : ι → E × ℝ → ℝ} {s u : UnitTime} {b' t : ℝ}

namespace Formula

variable {D : Formula E ι} {hv : ∀ i, InCube (v i)} {w : E × ℝ × ℝ}
    {L : Axis} {μ : ℝ} {K : Kit X Z}

open Tame.Radius
variable [FiniteDimensional ℝ E] {τ : ℝ → ℝ} {x' y' : ℝ → State}
    {Q : ℝ → ℝ → State} {w' : ℝ → E × ℝ × ℝ}

omit [Fintype ι] [FiniteDimensional ℝ E] in
lemma opposite_slow (h : D.Slow X v) : D.Slow X.opposite v := by
  simpa only [Slow,opposite_velocity,neg_eq_zero] using h

theorem forward (h : D.Slow X v) (hv : ∀ i, InCube (v i)) (L Z : Axis) (μ : ℝ) :
    Playable X L Z μ 1 false (D.capped.relation hv X) := by
  obtain ⟨K,hK⟩ := Device.ready D.flat hv X Z μ
  refine ⟨K,?_⟩
  intro τ x y ht hx hy hs hn hz he
  obtain ⟨Q,hq⟩ := slow_run h ht hx hy hs hn hz he
  exact hq.connect hK L

theorem backward (h : D.Slow X v) (hv : ∀ i, InCube (v i)) (L Z : Axis) (μ : ℝ) :
    Playable X L Z μ 1 true (D.capped.relation hv X.opposite) := by
  obtain ⟨K,hK⟩ := Device.ready D.flat hv X Z μ
  refine ⟨K,?_⟩
  intro τ x y ht hx hy hs hn hz he
  obtain ⟨Q,hq⟩ := slow_run (opposite_slow h) ht hx hy hs hn hz he
  have hh := hq.reverse
  rw [opposite_opposite] at hh
  exact hh.connect hK L

/-- Formula (profiles) with its original duration and cap. -/
def test (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m) : System.Move :=
  fun z => ∃ p ∈ D.box, ∃ ρ : ℝ, |ρ| ≤ 1 ∧ ∃ l ∈ Icc 0 z.1,
    move hv X D.left D.right p (ρ^2*‖z.2.1‖) l z.2.1 = z.2.2

omit [FiniteDimensional ℝ E] in
lemma subset (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ z, D.test hv X z → D.capped.relation hv X z := by
  rintro ⟨t,x,y⟩ ⟨p,hp,ρ,hρ,l,hl,hy⟩
  dsimp only at hl hy
  have hh : l/t ∈ UnitTime ∧ t * (l/t) = l := by
    rcases (hl.1.trans hl.2).eq_or_lt with ht|ht
    · subst t
      have := le_antisymm hl.2 hl.1
      subst l
      simp [UnitTime]
    exact ⟨⟨div_nonneg hl.1 ht.le,(div_le_one ht).mpr hl.2⟩,mul_div_cancel₀ _ ht.ne'⟩
  refine ⟨(p,l/t,ρ),⟨hp,hh.1,abs_le.mp hρ⟩,?_⟩
  simp only [Device.run,cap_eq,hh.2]
  exact hy

lemma menu_forward (h : D.Slow X v) (hv : ∀ i, InCube (v i)) (L Z : Axis) (μ : ℝ) :
    Menu X L Z μ false (D.test hv X) := by
  obtain ⟨U,r,hr,hu,he⟩ := D.capped.valid hv X Z
  refine ⟨U,hu,(forward h hv L Z μ).localEq he hr,?_⟩
  filter_upwards [Included.of_local hr he] with z hz ht y hy
  exact hz ht _ (D.subset hv X _ hy)

lemma menu_backward (h : D.Slow X v) (hv : ∀ i, InCube (v i)) (L Z : Axis) (μ : ℝ) :
    Menu X L Z μ true (D.test hv X.opposite) := by
  obtain ⟨U,r,hr,hu,he⟩ := D.capped.valid hv X.opposite (-Z)
  refine ⟨U,hu,(backward h hv L Z μ).localEq he hr,?_⟩
  filter_upwards [Included.of_local hr he] with z hz ht y hy
  exact hz ht _ (D.subset hv X.opposite _ hy)

end Formula
end Profile
end Motion
end STLC3
