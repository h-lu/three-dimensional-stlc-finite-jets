/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {σ : ℝ} {Δ : Finset ℝ}


namespace Inward
variable (W : h.Inward P g l r) (A : f.Scene b α μ R k)
    {x z : Fin n} {M : Value tiny}
include W A


lemma rising_fee (hj : h.Play P g l r false j) :
    Under (entryAt f C j) (amountAt f C j) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have U := W.phase A hj.cell hj.mem
  exact Spot.fee_under (W.charged A hj.cell hj.mem h₁) (W.charged A hj.cell hj.mem h₀)
    (U.fix_x h₀ h₁) (U.y_rises W.neg h₀).2

lemma rising_small (hj : h.Play P g l r false j) (he : entryAt f C j ≪ₐ P.G (f.spot C j 0)) :
    amountAt f C j ≪ₐ P.G (f.spot C j 1) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have U := W.phase A hj.cell hj.mem
  exact Spot.fee_remains_small (W.point hj.cell h₀).toBasic (U.fix_x h₀ h₁)
    (U.y_rises W.neg h₀).2 W.degree he

lemma linked_fees (hu : P.Uniform) (hj : h.Centered P g l r false j)
    (hj' : h.Centered P g l r false j') (J : h.Thread P g l r false j j') (he : j < j') :
    amountAt f C j ≪ₐ P.G (f.spot C j 1) ∧ amountAt f C j' ≪ₐ P.G (f.spot C j' 1) := by
  refine J.chain (fun u v => amountAt f C u ≪ₐ P.G (f.spot C u 1) ∧
    amountAt f C v ≪ₐ P.G (f.spot C v 1)) he ?_
    (fun _ _ _ _ _ _ _ _ _ h h' => ⟨h.1,h'.2⟩)
  intro u v hu' _ k₁ k₂ hl hh
  have hs := W.joint_equal A (hj.within hj' k₁ hu') k₂ hl hh (hu k₁.mem k₂.mem)
  have hf := (W.cross A k₁.cell k₂.cell ⟨hl,k₁.active,k₂.active,hh⟩).1
  exact ⟨hs.1,W.rising_small A k₂ (hs.2.trans (hf.profile P).upper)⟩

lemma segment_integral (hj : h.Centered P g l r false j)
    (hg : P.G (f.spot C j 1) ≲ₐ M) (ht : amountAt f C j ≲ₐ M) :
    P.offset (i j) (f.slotCharge j) (f.spot C j 0) -
      P.offset (i j) (f.slotCharge j) (f.spot C j 1) ≪ₐ M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have U := W.phase A hj.cell hj.mem
  have hy (u) (hh : u ∈ Icc (0:ℝ) 1) :=
    below (U.basic _ hh).yp.le (U.y_rises W.neg hh).2
  exact U.integral (fun u hh => (U.profile_compare hh h₁ (hy u hh)).trans hg)
    (fun u hh => (U.cost_compare hh h₁ (hy u hh)).trans ht) h₀ h₁
    (((f.spot C j 1).p_small C).trans (W.inside A hj h₁ hg ht).1)

end Inward
end Node
end Hierarchy.Family

end STLC3
