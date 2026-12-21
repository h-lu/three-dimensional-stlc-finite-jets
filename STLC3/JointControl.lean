/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JointEstimate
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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A


lemma joint (hk : C.Room K 2) (hj : h.Play P g l r false j)
    (hj' : h.Play P g l r false j') (he : j < j') (hh : Gap f P j j')
    (hu : h.Guard P g j ∨ h.Guard P g j') :
    (f.spot C j 1).Joint (f.spot C j' 0) P (i j) (i j') (f.slotCharge j) (f.slotCharge j')
      (h.groupCharge g) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hd := (W.cross A hj.cell hj'.cell ⟨he,hj.active,hj'.active,hh⟩).1
  have hm : (f.spot C j 1).VBound P (i j) (f.slotCharge j) (h.groupCharge g) :=
    hu.elim (fun h => h _ h₁) (fun h => (h _ h₀).next (W.charged A hj.cell hj.mem h₁) hd.symm)
  exact hm.joint (W.charged A hj'.cell hj'.mem h₀) hd ((W.charge hj.cell).trans
    (W.charge hj'.cell).symm) hk (f.slot_spread he)

lemma joinL (hk : C.Room K 2) (hj : h.Centered P g l r false j)
    (hj' : h.Play P g l r false j') (he : j < j') (hh : Gap f P j j')
    {M : Value tiny} (hg : P.G (f.spot C j 1) ≲ₐ M)
    (hr : h.groupCharge g*(f.spot C j 1).x ≲ₐ M) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ M ∧
    f.slotCharge j'*C.l₀ (i j') (f.spot C j' 0) ≲ₐ M :=
  (W.joint A hk hj.toPlay hj' he hh (.inl (W.guard A hj))).join hg hr

end Clear
end Node
end Hierarchy.Family

end STLC3
