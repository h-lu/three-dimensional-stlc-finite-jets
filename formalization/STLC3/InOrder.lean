/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalOrdering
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


lemma joint_test (hj : h.Centered P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hh : Gap f P j j') (hb : 1 < P.b) : P.B (i j') ≤ P.B (i j) := by
  let S := f.spot C j 1
  have hw := W.joint A W.room hj.toPlay hj' he hh (.inl (W.guard A hj))
  have hs := hw.left
  obtain ⟨ht,hl⟩ := W.joint_costs A hj hj' he hh
  have hp := W.vertical_prefix A hj
  have hm := ((hw.close.coord C (i j',false)).upper.mul_left _).trans hl
  have hy := hs.height_bound
  have hx := hs.control _ (same _) (W.joint_radius A hj hj' he hh).weak ht
  have hu := W.transport A hj.toPlay hj' he hh hx hy (same _)
  obtain ⟨hd,hl'⟩ := hu.columns hs.toBasic hy ht hm
  have hz := hs.z_err hx ht
  have hz' := hs.other_z hj'.mem ((W.charge hj.cell).1.trans (W.charge hj'.cell).2) hx hm
  obtain ⟨σ,t,hσ,hw',hv⟩ := solve_joint A hj.cell.2 hj'.cell.2 hs.toReport hs.valid W.neg hp
    hj.mem hj'.mem hd hl' (hz.trans hy) (hz'.trans hy)
  have htw := hu.twist
  rw [mul_sub] at htw
  have hf := hs.v_bracket hs.valid hj.mem hj'.mem W.neg hx (same _) hy hz hz'
  exact Spot.side_order hs.toBasic W.nonzero hb (hv.vert_lead A hj.cell.2 hj'.cell.2 he hσ hw'
    hs.small_unit (hs.unit hs.valid hj'.mem) ht hm hu.gap (htw.step hf)
    ((S.side_bound P (i j')).sub (S.side_bound P (i j))))

variable (U : h.OffTable C g P.rates)
include U

theorem in_order (hj : h.Centered P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hh : Gap f P j j') : P.B (i j') ≤ P.B (i j) := by
  rcases (show 1 ≤ P.b from W.degree).eq_or_lt with hb|hb
  · exact (W.linear_joint A U hj hj' he hh hb.symm).ge
  exact W.joint_test A hj hj' he hh hb

lemma v_order (hj : h.Centered P g l r false j) (hj' : h.Centered P g l r false j')
    (J : h.Thread P g l r false j j') : P.B (i j') ≤ P.B (i j) := by
  rcases J.order.eq_or_lt with rfl|he
  · exact le_rfl
  exact J.chain (fun u v => P.B (i v) ≤ P.B (i u)) he (fun _ _ hu _ x z h h' =>
    W.in_order A U (hj.within hj' x hu) z h h') (fun _ _ _ _ _ _ _ _ _ h h' => h'.trans h)

end Inward
end Node
end Hierarchy.Family

end STLC3
