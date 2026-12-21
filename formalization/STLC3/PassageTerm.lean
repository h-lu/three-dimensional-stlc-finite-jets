/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndividualScale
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

def Reads (h : f.Node a I) (g : Fin B) (J : Individual C d) :=
  ∀ j, h.Present g.val (g.val+1) j → ∀ ρ ∈ Icc (0:ℝ) 1, J.Leads (f.spot C j ρ)

lemma Reads.point {J : Individual C d} (U : h.Reads g J) (hr : r ≤ B)
    (hj : h.Cell g l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) : J.Leads (f.spot C j ρ) :=
  U j (hj.present hr) ρ hρ

lemma Passage.term (W : h.Passage P g l r x j j' z) (d : Label m) :
    ∃ J : Individual C d, h.Reads g J := by
  by_cases he : (support (C.G d)).Nonempty
  · obtain ⟨u,hu,hh⟩ := W.first d he
    exact ⟨⟨u,.inl hu⟩,fun _ hv _ hρ => .inl (hh _ hv _ hρ)⟩
  exact ⟨⟨_,.inr ⟨rfl,he⟩⟩,fun _ _ _ _ => .inr he⟩

end Node
end Hierarchy.Family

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

lemma left : h.Play P g l r false x := W.complete.left
lemma right : h.Play P g l r false z := W.complete.right
lemma start : h.Play P g l r true j := W.complete.path.start
lemma stop : h.Play P g l r true j' := W.complete.path.stop

lemma large (U : h.Reads g J) : J.Leads (f.spot C x 1) :=
  U.point W.bound W.left.cell (right_mem_Icc.mpr zero_le_one)

lemma small (U : h.Reads g L₀) : L₀.Leads (f.spot C z 0) :=
  U.point W.bound W.right.cell (left_mem_Icc.mpr zero_le_one)

lemma cost : f.slotCharge j ≍ₐ f.slotCharge x :=
  (W.charge W.start.cell).trans (W.charge W.left.cell).symm

include A

lemma large_turn :
    (f.spot C j 0).Turn (f.spot C x 1) P (i j) (i x) (f.slotCharge j) (f.slotCharge x) :=
  W.turn_in A W.left.cell W.start.cell W.left.mem W.start.mem W.complete.before W.complete.first

lemma initial : (f.spot C x 1).Charged P (i x) false (f.slotCharge x) :=
  (W.large_turn A).lateral

lemma final : (f.spot C z 0).Charged P (i z) false (f.slotCharge z) :=
  W.charged A W.right.cell W.right.mem (left_mem_Icc.mpr zero_le_one)

lemma size (J : Individual C (i x)) :
    J.Size (f.spot C x 1) (f.slotCharge x) (J.scale (f.spot C x 1) (f.slotCharge x)) :=
  J.size (W.initial A)

lemma width (U : h.Reads g J) : J.scale (f.spot C x 1) (f.slotCharge x) ≲ₐ (f.spot C x 1).y := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hc := (W.large_turn A).close
  have hv := W.initial A
  have hu := (W.cost.2.mul hc.radial.lower).trans
    (((W.phase A W.start.cell W.start.mem).radial_price h₀).trans hc.lateral.upper)
  exact Individual.Size.limit ⟨hu,((W.large U).bound hv.toReport hv.member).trans hv.height_bound,
    (W.phase A W.left.cell W.left.mem).lateral_price h₁⟩

end Passage
end Node
end Hierarchy.Family

end STLC3
