/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndividualTurn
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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

theorem reference_contest {J : Individual C (i j)}
    (hj : h.Play P g l r false j) (hj' : h.Play P g l r true j')
    (he : j < j') (hh : Gap f P j j') (hi : i j' = V.ref.val)
    (hn : C.ε < 0) (hJ : J.Leads (f.spot C j 1))
    (hf : J.amount (f.spot C j 1) ≲ₐ M)
    (ht : f.slotCharge j'*(f.spot C j 1).x ≲ₐ M)
    (hm : f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ M)
    (hy : M ≲ₐ (f.spot C j 1).y) :
    f.bill j ≲ₐ M ∧
      Slack (scalar tiny (J.a:ℝ)*J.amount (f.spot C j 1)+
        (f.spot C j 1).radialCost C (i j') (f.slotCharge j'))
      ((f.spot C j 1).slopeCost C (i j) (f.slotCharge j)) M := by
  let S := f.spot C j 1
  have w := W.turn_in A hj.cell hj'.cell hj.mem hj'.mem he hh
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hc := W.zone.prefY A (hj'.cell.present W.bound) hj'.mem h₀
  have hp := (below (f.bill_nonneg j) (f.bill_mono he.le)).trans (hc.trans w.close.lateral.upper)
  have hb := w.individual_mass hi hJ hf ht hm
  have hs := w.lateral
  have ht' : f.slotCharge j'*C.d₀ (i j') S ≲ₐ M := by rw [hi,C.reference_d]; exact ht
  have hu := W.relative_transport A hj hj' he hh hb hy ((hJ.amount hs.toBasic).upper.trans hf)
    (by rw [hi,hs.toBasic.reference_zero,mul_zero]; exact no_size _)
  obtain ⟨hl,hd⟩ := hu.columns hs.toBasic hy hm ht'
  obtain ⟨s,t,hs₁,hs₂,hx,hy'⟩ := solve_turn hs.toReport hs.valid hp hj'.mem hj.mem hd hl
    ((hs.other_z hj'.mem w.price.2 hb ht').trans hy) ((hs.z_err hb hm).trans hy)
  have hv : f.Tests j j' 1 t s := A.actual.eliminate hj.cell.2 hj'.cell.2
    (by rw [one_mul,add_right_comm]; exact hx) (by rw [one_mul,add_right_comm]; exact hy')
  have htw := hu.twist
  rw [mul_sub] at htw
  have hs' := htw.step (hs.bracket hJ hi hb hy hf hm)
  have he' : C.sign*S.thrust J (f.slotCharge j) ≲ₐ M :=
    (C.sign_unit _).1.trans (Spot.thrust_bound hf hm)
  obtain ⟨hbill,hr⟩ := hv.turn_lead A hj.cell.2 hj'.cell.2 he hs₂ hs₁
    (hs.toBasic.lc_size C).1 (hs.toBasic.dc_size C).1 hs.small_unit (hs.unit hs.valid hj'.mem)
    hm ht' hs' he' hu.gap w.price.symm (comparable_self _)
  rw [add_comm (_ * (f.slotCharge j * _)),mul_comm (Spot.lc _ _) (Spot.dc _ _)] at hr
  exact ⟨hbill,Spot.exit_individual J hn w.price (hs.toBasic.reduce (f.debit j).1 hr)⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
