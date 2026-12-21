/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnBounds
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
variable (W : h.Clear P g l r) (D₀ : h.Split P g)
include W D₀

lemma small_all (hj : h.Play P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (ht : f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≲ₐ h.groupCharge g*(f.spot C j ρ).x) :
    h.Throughout C g (fun S => C.l₀ (i j) S ≪ₐ S.x) := by
  rcases D₀ _ hj.mem with hh|hh
  · exact hh
  have hx := hh _ (hj.cell.present W.bound) _ hρ
  have hl := ((W.charge hj.cell).2.mul_faint hx)
  have hu := (W.point hj.cell hρ).weight W.zone.valid hj.mem
  exact (hl.not_ge (mul_pos (f.slotCharge_pos _) hu).ne' ht).elim

lemma big_all (hj : h.Play P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (ht : h.groupCharge g*(f.spot C j ρ).x ≲ₐ f.slotCharge j*C.l₀ (i j) (f.spot C j ρ)) :
    h.Throughout C g (fun S => S.x ≪ₐ C.l₀ (i j) S) := by
  rcases D₀ _ hj.mem with hh|hh
  · have hx := hh _ (hj.cell.present W.bound) _ hρ
    have hl := ((W.charge hj.cell).1.mul_faint hx)
    have hu := (W.charge hj.cell).symm.ne (f.slotCharge_pos _).ne'
    exact (hl.not_ge (mul_ne_zero hu (W.point hj.cell hρ).xp.ne') ht).elim
  exact hh

lemma split_any (hj : h.Play P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≪ₐ h.groupCharge g*(f.spot C j ρ).x ∨
    h.groupCharge g*(f.spot C j ρ).x ≪ₐ f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) :=
  (D₀ _ hj.mem).imp (fun hh => (W.charge hj.cell).1.mul_faint
    (hh _ (hj.cell.present W.bound) _ hρ)) (fun hh =>
    (W.charge hj.cell).2.mul_faint (hh _ (hj.cell.present W.bound) _ hρ))

end Clear
end Node
end Hierarchy.Family

end STLC3
