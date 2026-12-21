/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}


def Pattern.rates (P : Pattern C) : Finset ℝ :=
  Finset.univ.image (fun i : Label m => (P.a:ℝ)+V.height i)

lemma Pattern.mem_rates (P : Pattern C) (i : Label m) :
    (P.a:ℝ)+V.height i ∈ P.rates :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

end FastSector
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

variable (U : h.OffTable C g P.rates)
include U

lemma linear_fee (hj : h.Play P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hb : P.b = 1) (hl : f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≲ₐ P.G (f.spot C j ρ)) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≪ₐ P.G (f.spot C j ρ) :=
  smaller fun he => U.linear A W.zone (hj.cell.present W.bound) hρ W.nonzero hj.mem hb
    (P.mem_rates _) ⟨hl,he⟩

lemma linear_joint (hj : h.Centered P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hh : Gap f P j j') (hb : P.b = 1) : P.B (i j) = P.B (i j') := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hw := W.joint A W.room hj.toPlay hj' he hh (.inl (W.guard A hj))
  have hg := hw.close.profile P
  have ht := W.joint_costs A hj hj' he hh
  exact hw.read_eq (W.joint_radius A hj hj' he hh).weak
    (W.linear_fee A U hj.toPlay h₁ hb ht.1)
    ((W.linear_fee A U hj' h₀ hb (ht.2.trans hg.upper)).trans hg.lower) W.nonzero

end Inward
end Node
end Hierarchy.Family

end STLC3
