/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ClassOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

open FastSector
variable {ν : Power} {σ : ℝ}

variable {C : Finset Power}

variable {h} {d e : Label m} {k : ℕ}

variable {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {n₀ : ℕ}
    (A : f.Scene b α μ R n₀) (hr : AxisChoice.Ready F X)


/-- A finite positive power type with the active axial order required
for the weighted coordinates of Section 20. -/
structure Comparable (h : f.Node a I) (V : View H) (ν : Power) (l r : ℕ) : Prop where
  exponent : ν.d ≤ ν.n
  power : h.Resonant V ν l r
  carrier : ∃ d ∈ I, V.Carrier d ν
  radius : ∀ P Q, h.Inside l r P → h.Inside l r Q → V.rad P ≲ₐ V.rad Q
  width : ∀ P Q, h.Inside l r P → h.Inside l r Q → V.width P ≲ₐ V.width Q

structure SeparatedPowers (h : f.Node a I) (V : View H) (C : Finset Power) (l r : ℕ) : Prop where
  between : h.BetweenPowers V C l r
  narrow : ∀ Q, h.Inside l r Q → V.width Q ≪ₐ V.rad Q
  horizontal : V.ref.val ∈ I ∧ ∀ Q, h.Inside l r Q → V.Horizontal V.ref Q
  vertical : ∃ d ∈ I, ∀ Q, h.Inside l r Q → V.Vertical d Q
  classes : ∀ d ∈ I, (∀ Q, h.Inside l r Q → V.Horizontal d Q) ∨
    (∀ Q, h.Inside l r Q → V.Vertical d Q) ∨ (∀ Q, h.Inside l r Q → V.Slow d Q)

lemma Window.ref_mem (W : h.Window V l r) : V.ref.val ∈ I := by
  obtain ⟨_,he⟩ := W.fits.exists
  exact he.nearest.1

include A hr in
theorem Stable.alternatives (S : h.Stable V C l r) (hc : H.Includes C) :
    h.Long V l r ∨ (∃ ν ∈ C, h.Comparable V ν l r) ∨ h.SeparatedPowers V C l r := by
  by_cases hl : h.Long V l r
  · exact .inl hl
  right
  by_cases he : ∃ ν ∈ C, h.Resonant V ν l r
  · obtain ⟨ν,hν,hh⟩ := he
    have W := S.toWindow
    exact .inl ⟨ν,hν,W.at_least_one A hh W.before.inside,hh,hh.carrier hl,
      fun _ _ hp hq => W.common_radius A hh hr hp hq,
      fun _ _ hp hq => W.common_width A hh hr hp hq⟩
  have hb : h.BetweenPowers V C l r := fun ν hn hv => he ⟨ν,hn,hv⟩
  exact .inr ⟨hb,fun _ hq => S.narrow hc hb A hq,
    ⟨S.toWindow.ref_mem,fun Q _ => V.ref_horizontal hr Q⟩,S.vertical_exists hc hb hr hl,
    fun d _ => S.classify hc hb hr d⟩

end Node
end Hierarchy.Family
end STLC3
