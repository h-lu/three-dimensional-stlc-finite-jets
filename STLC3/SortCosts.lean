/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortPressure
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

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

namespace Sorting
variable (W : h.Sorting P g l r L Δ) (A : f.Scene b α μ R k)
include W A


lemma left_cost (hx : h.Play P g l r false x) (hj : h.Play P g l r true j)
    (he : x < j) (hh : Gap f P x j)
    (hg : P.G (f.spot C x 1) ≲ₐ M) (hd : amountAt f C x ≲ₐ M) :
    Slack ((f.spot C x 1).torque P (i x))
      ((f.spot C x 1).slopeCost C (i x) (f.slotCharge x)) M := by
  have ht := W.exit_minor A hx hj he hh hg hd
  have hv := W.exit_estimate A W.quiet hx hj he hh hg ht.weak hd
  have hw := Spot.exit_neg W.neg ((W.charge hj.cell).trans (W.charge hx.cell).symm) hv.2
  exact hw.drop (Spot.radial_pos (W.point hx.cell (right_mem_Icc.mpr zero_le_one)) W.zone.valid
    hj.mem (f.slotCharge_pos _) (A.order_pos _)).le

lemma right_cost (hj : h.Play P g l r true j) (hx : h.Play P g l r false x)
    (he : j < x) (hh : Gap f P j x)
    (hg : P.G (f.spot C x 0) ≲ₐ M) (hd : entryAt f C x ≲ₐ M) :
    Slack (scalar tiny (-((P.a:ℝ)*P.B (i x)))*P.G (f.spot C x 0))
      ((f.spot C x 0).slopeCost C (i x) (f.slotCharge x)) M := by
  have ht := W.entry_minor A hj hx he hh hg hd
  have hv := W.entry_estimate A W.quiet hj hx he hh hg ht.weak hd
  obtain ⟨e,hu,hw⟩ := Spot.entry_neg W.neg ((W.charge hj.cell).trans (W.charge hx.cell).symm) hv.2
  have hn := Spot.radial_pos (W.point hx.cell (left_mem_Icc.mpr zero_le_one)) W.zone.valid
    hj.mem (f.slotCharge_pos j) (A.order_pos _)
  have h₀ := W.charged A hx.cell hx.mem (left_mem_Icc.mpr zero_le_one)
  have hr := mul_nonneg (scalar_le.mpr (Nat.cast_nonneg (α := ℝ) (V.height (i x))))
    (mul_pos h₀.pos h₀.positive).le
  refine ⟨e,hu,?_⟩
  rw [show scalar tiny (-((P.a:ℝ)*P.B (i x))) = -scalar tiny ((P.a:ℝ)*P.B (i x)) from rfl,
    Spot.slopeCost]
  rw [Spot.entryTerm,Spot.torque] at hw
  change 0 ≤ scalar tiny (V.height (i x))*(f.slotCharge x*C.l₀ (i x) (f.spot C x 0)) at hr
  linarith only [hw,hr,hn]

end Sorting
end Node
end Hierarchy.Family

end STLC3
