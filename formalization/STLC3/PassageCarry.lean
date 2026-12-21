/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassiveCarry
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

lemma start_gap : Jump f P x j :=
  ⟨W.complete.before,W.left.active,W.start.active,W.complete.first⟩

lemma end_gap : Jump f P j' z :=
  ⟨W.complete.after,W.stop.active,W.right.active,W.complete.last⟩

lemma fee (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (hy : h.Cell g l r y) (he : x < y) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    f.slotCharge y*(f.spot C y ρ).x ≪ₐ M := by
  have hr := (W.follows W.left.cell hy he (right_mem_Icc.mpr zero_le_one) hρ).dx W.neg
  exact (((W.charge hy).1.trans (W.charge W.left.cell).2).mul hr.weak).faint ht

include A

lemma carry_thread (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (hy : h.Thread P g l r true j y) (hb : (f.spot C j 0).Holding M) :
    (f.spot C j 0).Carry (f.spot C y 1) M := by
  refine hy.transit (fun S D => S.Holding M → S.Carry D M) ?_ ?_ ?_ hb
  · intro v hv he hu
    obtain ⟨J,hJ⟩ := W.term (i v)
    exact (W.phase A hv.cell hv.mem).narrow W.neg (hJ _ (hv.cell.present W.bound)) hu
      (W.fee ht hv.cell (W.complete.before.trans_le he.1) (left_mem_Icc.mpr zero_le_one))
      (right_mem_Icc.mpr zero_le_one)
  · intro u v _ _ hu hv he hh
    exact W.toClear.carry A hu.cell hv.cell ⟨he,hu.active,hv.active,hh⟩
  exact fun _ _ _ ha hb hs => (ha hs).trans (hb (ha hs).finish)

variable (U : h.Reads g J)
include U

lemma hold (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M) :
    (f.spot C x 1).Holding M := by
  have he := (W.radial A U hs).resume ((W.cost.1.mul_right _).faint ht)
  exact ⟨((f.spot C x 1).p_size C).2.faint he,(f.spot C x 1).yp_size.trans
    (W.mass A U hs),W.altitude A U hs⟩

lemma enter (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M) :
    (f.spot C x 1).Carry (f.spot C j 0) M :=
  W.toClear.carry A W.left.cell W.start.cell W.start_gap (W.hold A U hs ht)

lemma through (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M) :
    (f.spot C x 1).Carry (f.spot C j' 1) M := by
  have he := W.enter A U hs ht
  exact he.trans (W.carry_thread A ht W.complete.path he.finish)

lemma arrive (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M) :
    (f.spot C x 1).Carry (f.spot C z 0) M := by
  have he := W.through A U hs ht
  exact he.trans (W.toClear.carry A W.stop.cell W.right.cell W.end_gap he.finish)

end Passage
end Node
end Hierarchy.Family

end STLC3
