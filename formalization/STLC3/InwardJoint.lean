/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardPosition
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


lemma inside (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hg : P.G (f.spot C j ρ) ≲ₐ M) (hl : f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≲ₐ M) :
    (f.spot C j ρ).mass ≲ₐ M ∧ (f.spot C j ρ).Q C -
      (scalar tiny (P.B (i j))*P.G (f.spot C j ρ) +
        f.slotCharge j*C.l₀ (i j) (f.spot C j ρ)) ≪ₐ M :=
  W.portion A hj hρ hg (W.minor A hj hρ hg hl).weak hl

lemma joint_radius (hj : h.Centered P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hh : Gap f P j j') :
    h.groupCharge g*(f.spot C j 1).x ≪ₐ P.G (f.spot C j 1) := by
  apply smaller
  intro hg
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hl := W.joinL A W.room hj hj' he hh hg (same _)
  exact unit_of_ne (mul_pos (h.group_positive g) (W.point hj.cell h₁).xp).ne'
    (W.minor A hj h₁ hg hl.1)

lemma joint_costs (hj : h.Centered P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hh : Gap f P j j') :
    f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ P.G (f.spot C j 1) ∧
    f.slotCharge j'*C.l₀ (i j') (f.spot C j' 0) ≲ₐ P.G (f.spot C j 1) :=
  W.joinL A W.room hj hj' he hh (same _) (W.joint_radius A hj hj' he hh).weak

lemma joint_equal (hj : h.Centered P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hh : Gap f P j j') (hb : P.B (i j) = P.B (i j')) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≪ₐ P.G (f.spot C j 1) ∧
    f.slotCharge j'*C.l₀ (i j') (f.spot C j' 0) ≪ₐ P.G (f.spot C j 1) :=
  (W.joint A W.room hj.toPlay hj' he hh (.inl (W.guard A hj))).equal
    (same _) (W.joint_radius A hj hj' he hh).weak hb

end Inward
end Node
end Hierarchy.Family

end STLC3
