/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnLower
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


lemma charged (hj : h.Cell g l r j) (hd : (i j,τ) ∈ P.roles) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Charged P (i j) τ (f.slotCharge j) :=
  ⟨W.point hj hρ,W.zone.valid,hd,f.slotCharge_pos _,Record.paid C hj.2 hρ,
    Record.budget_small A C hj.2 hρ⟩

lemma turn_out (hj : h.Cell g l r j) (hj' : h.Cell g l r j')
    (hm : (i j,true) ∈ P.roles) (hm' : (i j',false) ∈ P.roles)
    (he : j < j') (hh : Gap f P j j') :
    (f.spot C j 1).Turn (f.spot C j' 0) P (i j) (i j') (f.slotCharge j) (f.slotCharge j') := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc,ha⟩ := W.cross A hj hj' ⟨he,Resting.excludes hm,Resting.excludes hm',hh⟩
  refine ⟨W.charged A hj hm h₁,W.charged A hj' hm' h₀,(W.charge hj).trans
    (W.charge hj').symm,hc,?_⟩
  exact ha.imp (Record.paid_right C) (fun h => (W.charge hj).1.faint h)

lemma turn_in (hj : h.Cell g l r j) (hj' : h.Cell g l r j')
    (hm : (i j,false) ∈ P.roles) (hm' : (i j',true) ∈ P.roles)
    (he : j < j') (hh : Gap f P j j') :
    (f.spot C j' 0).Turn (f.spot C j 1) P (i j') (i j) (f.slotCharge j') (f.slotCharge j) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc,ha⟩ := W.cross_back A hj hj' ⟨he,Resting.excludes hm,Resting.excludes hm',hh⟩
  refine ⟨W.charged A hj' hm' h₀,W.charged A hj hm h₁,(W.charge hj').trans
    (W.charge hj).symm,hc,?_⟩
  exact ha.imp (fun h => (Record.connects C h (i j)).symm.trans (Record.paid C hj.2 h₁))
    (fun h => (W.charge hj').1.faint h)

end Clear
end Node
end Hierarchy.Family

end STLC3
