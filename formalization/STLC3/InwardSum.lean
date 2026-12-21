/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardFees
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


lemma radial_sum (hu : P.Uniform) (J : h.Complete P g l r false x j j' z)
    (hd : (d,false) ∈ P.roles)
    (hg : P.G (f.spot C j' 1) ≲ₐ M) (ht : amountAt f C j' ≲ₐ M) :
    Slack (P.radialPart d (f.spot C j 0)) (P.radialPart d (f.spot C j' 1)) M ∧
      P.G (f.spot C j 0) ≲ₐ M ∧ entryAt f C j ≲ₐ M ∧ amountAt f C j ≲ₐ M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have bound {w} (hw : h.Play P g l r false w) (he : w ∈ Icc j j') :
      P.G (f.spot C w 1) ≲ₐ M ∧ amountAt f C w ≲ₐ M ∧
      P.G (f.spot C w 0) ≲ₐ M ∧ entryAt f C w ≲ₐ M := by
    have K₀ := J.path.piece he (right_mem_Icc.mpr J.path.order) he.2 hw J.path.stop
    have hG := (W.v_rise A W.neg K₀ h₁ h₁ (fun _ => le_rfl)).2.weak.trans hg
    have hT : amountAt f C w ≲ₐ M := by
      rcases he.2.eq_or_lt with rfl|hl
      · exact ht
      exact (W.linked_fees A hu (J.centered hw he) J.stop K₀ hl).1.weak.trans hG
    exact ⟨hG,hT,(W.v_rise A W.neg K₀ h₀ h₁ (fun _ => zero_le_one)).2.weak.trans hg,
      (W.rising_fee A hw).weak.trans hT⟩
  obtain ⟨_,hm,hg₀,ht₀⟩ := bound J.path.start (left_mem_Icc.mpr J.path.order)
  refine ⟨?_,hg₀,ht₀,hm⟩
  refine J.path.transit (fun S D => Slack (P.radialPart d S) (P.radialPart d D) M)
    ?_ ?_ (fun _ _ _ he he' => he.trans he')
  · intro w hw he
    obtain ⟨hG,hT,_⟩ := bound hw he
    exact Spot.radial_step (W.rising_fee A hw) hT
      (W.segment_integral A (J.centered hw he) hG hT) (hu hd hw.mem)
  intro u v _ hv hu' hv' hl hh
  obtain ⟨_,_,hG,hT⟩ := bound hv' hv
  have hc := (W.cross A hu'.cell hv'.cell ⟨hl,hu'.active,hv'.active,hh⟩).1
  exact hc.radial_step (W.inside A (J.centered hv' hv) h₀ hG hT).1 hG d

theorem radial_conservation (hu : P.Uniform) (J : h.Complete P g l r false x j j' z)
    (ha : (P.a:ℝ)*P.B (i j) < 0) (ht : amountAt f C j' ≲ₐ P.G (f.spot C j' 1)) :
    P.G (f.spot C j 0) ∼ₐ P.G (f.spot C j' 1) ∧
      amountAt f C j ≲ₐ P.G (f.spot C j' 1) := by
  obtain ⟨hw,hg,hl,hm⟩ := W.radial_sum A hu J J.path.start.mem (same _) ht
  have H₀ := W.entry_minor A J.left J.path.start J.before J.first hg hl
  have H₁ := W.exit_minor A J.path.stop J.right J.after J.last (same _) ht
  have hb := (W.radius_cost J.left _).1.faint H₀
  have he := (W.radius_cost J.right _).1.faint H₁
  have h₀ := W.turn_out A J.left.cell J.path.start.cell J.left.mem J.path.start.mem J.before J.first
  have h₁ := W.turn_in A J.path.stop.cell J.right.cell J.path.stop.mem J.right.mem J.after J.last
  have hp := (h₀.lateral_price W.quiet hg hb.weak hl).resume hb
  have hq := (h₁.lateral_price W.quiet (same _) he.weak ht).resume he
  have hr := Spot.radial_ends hp hq ha W.degree hw
  have hU := W.v_rise A W.neg J.path (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (fun _ => zero_le_one)
  exact ⟨hU.2.2.both hr,hm⟩

end Inward
end Node
end Hierarchy.Family

end STLC3
