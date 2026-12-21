/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnInequality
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

variable {M : Value tiny} 

theorem contest_out (hj : h.Play P g l r true j) (hj' : h.Play P g l r false j')
    (he : j < j') (hh : Gap f P j j') (ha : P.A (i j) = 0)
    (hg : P.G (f.spot C j 1) ≲ₐ M)
    (ht : f.slotCharge j*C.d₀ (i j) (f.spot C j 1) ≲ₐ M)
    (hm : f.slotCharge j'*C.l₀ (i j') (f.spot C j 1) ≲ₐ M)
    (hy : M ≲ₐ (f.spot C j 1).y) :
    f.bill j ≲ₐ M ∧
      Slack ((f.spot C j 1).contest C (i j) (i j') (f.slotCharge j) (f.slotCharge j'))
      (C.sign*(f.spot C j 1).drive P (i j') (f.slotCharge j')) M := by
  let S := f.spot C j 1
  have w := W.turn_out A hj.cell hj'.cell hj.mem hj'.mem he hh
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hp := W.zone.prefY A (hj.cell.present W.bound) hj.mem h₁
  have hb := w.mass hg ht hm
  have hs := w.horizontal
  have hu := W.transport A hj hj' he hh hb hy hg
  obtain ⟨hd,hl⟩ := hu.columns hs.toBasic hy ht hm
  obtain ⟨s,t,hs₁,hs₂,hx,hy'⟩ := solve_turn hs.toReport hs.valid hp hj.mem hj'.mem hd hl
    ((hs.z_err hb ht).trans hy) ((hs.other_z hj'.mem w.price.1 hb hm).trans hy)
  have hv : f.Tests j j' 1 s t := A.actual.eliminate hj.cell.2 hj'.cell.2
    (by rw [one_mul]; exact hx) (by rw [one_mul]; exact hy')
  have htw := hu.twist
  rw [mul_sub] at htw
  have ht' := htw.step (w.bracket_out ha hg ht hm hy)
  have he' : -C.sign*S.drive P (i j') (f.slotCharge j') ≲ₐ M := by
    rw [neg_mul,Dominated.neg_left]
    exact (C.sign_unit _).1.trans (Spot.drive_bound hg hm)
  obtain ⟨hbill,hr⟩ := hv.turn_lead A hj.cell.2 hj'.cell.2 he hs₁ hs₂
    (hs.toBasic.dc_size C).1 (hs.toBasic.lc_size C).1 hs.small_unit (hs.unit hs.valid hj'.mem)
    ht hm ht' he' hu.gap (comparable_self _) w.price.symm
  have hk := hs.toBasic.reduce (f.debit j).1 hr
  rw [neg_mul,neg_neg] at hk
  exact ⟨hbill,hk⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
