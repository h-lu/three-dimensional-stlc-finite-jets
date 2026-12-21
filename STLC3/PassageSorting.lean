/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndividualOrder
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

variable (U' : h.Reads g L₀)
include U'

theorem sort_height (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ M)
    (hl : f.slotCharge z*C.l₀ (i z) (f.spot C z 0) ≲ₐ M) :
    Slack (scalar tiny (L₀.key.2:ℝ)*L₀.amount (f.spot C z 0))
      (scalar tiny (J.key.2:ℝ)*J.amount (f.spot C x 1)) M := by
  by_cases hf : J.amount (f.spot C x 1) ≪ₐ M
  · by_cases hg : L₀.amount (f.spot C z 0) ≪ₐ M
    · exact Slack.of_error ((Faint.unit_mul (scalar_size _ _) hg).sub
        (Faint.unit_mul (scalar_size _ _) hf))
    obtain ⟨L,he,hy⟩ := L₀.rescale (W.final A) (W.small U') (W.arrival_amount A U U' hs ht hl) hg
    exact (W.curvature A U U' (hs.trans he.1) (ht.trans he.1) (hl.trans he.1)
      (hy.trans (W.passage_level A).lower)).scale he.2
  obtain ⟨L,he,hy⟩ := J.rescale (W.initial A) (W.large U) hs.height hf
  exact (W.curvature A U U' (hs.trans he.1) (ht.trans he.1) (hl.trans he.1) hy).scale he.2

end Passage
end Node
end Hierarchy.Family

end STLC3
