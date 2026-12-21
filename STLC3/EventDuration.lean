/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransverseThread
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
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn

omit D₀ in
lemma outward_bill (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hg : P.G (f.spot C j ρ) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j ρ).x ≲ₐ M) :
    f.bill j ≲ₐ M := by
  obtain ⟨y,z,hy,hz,J,he,hh⟩ := hj.stop
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := (W.v_fall A hn J hρ h₁ (fun _ => hρ.2)).2.trans hg
  have hu := ((W.v_fixed A J hρ h₁).lower.mul_left _).trans hr
  have hb := W.exit_estimate A ha J.stop hz he hh ht hu (W.end_upper A ha hk hn hy ht hu)
  exact (below (f.bill_nonneg j) (f.bill_mono J.order)).trans hb.1

omit D₀ in
lemma event_duration (hj : h.Event P g l r j) (hy : h.Cell g l r y) (he : y ≤ j) :
    f.span y ≲ₐ eventSize f C j := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := W.outward_bill A ha hk hn hj.toCentered h₁ hj.level.1 (W.event_radius hj).weak
  exact ((((W.charge hj.cell).1.trans (W.charge hy).2).mul_right _).trans
    ((f.earlier_cost he).trans hu)).remove_left (f.slotCharge_pos j).ne'

omit A D₀ ha hk in
lemma event_decreasing (hj : h.Event P g l r j) (hy : h.Event P g l r y)
    (he : j ≤ y) (hl : i j = i y) : eventSize f C y ≲ₐ eventSize f C j := by
  rcases he.eq_or_lt with rfl|he
  · exact same _
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hp := W.follows hj.cell hy.cell he h₁ h₁
  rw [eventSize,eventSize,hl]
  exact FastSector.Pattern.unit_down C (W.point hy.cell h₁).toBasic
    (W.point hj.cell h₁).toBasic _ (hp.sx hn).weak (hp.sy hn).weak

end Clear
end Node
end Hierarchy.Family

end STLC3
