/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassageTerm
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

variable (U : h.Reads g J)
include A U

lemma estimate (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    f.bill x ≲ₐ M ∧
      Slack (scalar tiny (J.a:ℝ)*J.amount (f.spot C x 1)+
        (f.spot C x 1).radialCost C (i j) (f.slotCharge j))
        ((f.spot C x 1).slopeCost C (i x) (f.slotCharge x)) M := by
  have hv := W.size A J
  have hu := (W.cost.1.mul_right _).trans hv.radius
  have he := W.reference_contest A W.left W.start W.complete.before W.complete.first
    W.reference W.neg (W.large U) hv.height hu hv.fee (W.width A U)
  exact ⟨he.1.trans hs.limit,he.2.scale hs.limit⟩

lemma mass (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    (f.spot C x 1).mass ≲ₐ M :=
  (W.large_turn A).individual_mass W.reference (W.large U)
    hs.height ((W.cost.1.mul_right _).trans hs.radius) hs.fee

lemma altitude (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    (f.spot C x 1).z ≲ₐ M := by
  apply (W.initial A).toBasic.altitude (W.mass A U hs)
  rw [Record.charge_end A C W.left.cell.2,Dominated.neg_left]
  exact (W.estimate A U hs).1

lemma radial (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    (f.spot C x 1).P C - f.slotCharge j*(f.spot C x 1).x ≪ₐ M :=
  (W.large_turn A).exact_radius W.reference (W.mass A U hs)
    ((W.cost.1.mul_right _).trans hs.radius)

lemma transverse (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    (f.spot C x 1).Q C -
      (J.amount (f.spot C x 1) + f.slotCharge x*C.l₀ (i x) (f.spot C x 1)) ≪ₐ M :=
  (W.initial A).value (W.large U) (W.mass A U hs) hs.height hs.fee

end Passage
end Node
end Hierarchy.Family

end STLC3
