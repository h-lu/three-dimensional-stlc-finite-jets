/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassageCarry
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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

namespace Passage
variable (W : h.Passage P g l r x j j' z) (A : f.Scene b α μ R k)
    {J : Individual C (i x)} {L₀ : Individual C (i z)}
include W

variable (U : h.Reads g J)
include A U

variable (U' : h.Reads g L₀)
include U'

lemma arrival_amount (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (hl : f.slotCharge z*C.l₀ (i z) (f.spot C z 0) ≲ₐ M) :
    L₀.amount (f.spot C z 0) ≲ₐ M :=
  (W.final A).amount (W.small U') (W.arrive A U hs ht).finish.bound hl

lemma arrival_value (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (hl : f.slotCharge z*C.l₀ (i z) (f.spot C z 0) ≲ₐ M) :
    (f.spot C z 0).Q C -
      (L₀.amount (f.spot C z 0) + f.slotCharge z*C.l₀ (i z) (f.spot C z 0)) ≪ₐ M :=
  (W.final A).value (W.small U') (W.arrive A U hs ht).finish.bound
    (W.arrival_amount A U U' hs ht hl) hl

lemma connection (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (hl : f.slotCharge z*C.l₀ (i z) (f.spot C z 0) ≲ₐ M) :
    J.amount (f.spot C x 1) + f.slotCharge x*C.l₀ (i x) (f.spot C x 1) -
      (L₀.amount (f.spot C z 0) + f.slotCharge z*C.l₀ (i z) (f.spot C z 0)) ≪ₐ M :=
  ((W.transverse A U hs).reverse.step ((W.arrive A U hs ht).q C).reverse).step
    (W.arrival_value A U U' hs ht hl)

omit U' in
lemma past {y : Fin n} (hy : h.Cell g l r y) (he : y ≤ x)
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    f.slotCharge x*(f.spot C y ρ).x ≲ₐ M :=
  ((W.charge W.left.cell).1.mul_right _).trans
    (W.paid_radius hy W.left.cell he hρ (right_mem_Icc.mpr zero_le_one)
      (W.estimate A U hs).1 (((W.charge W.left.cell).2.mul_right _).trans hs.radius))

omit U' in
lemma negligible {y : Fin n} (hy : h.Cell g l r y) (he : y ≤ x)
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (hd : (f.spot C x 1).x ≪ₐ (f.spot C y ρ).x) :
    f.slotCharge x*(f.spot C x 1).x ≪ₐ M :=
  (hd.mul_left _).trans (W.past A U hy he hρ hs)

end Passage
end Node
end Hierarchy.Family

end STLC3
