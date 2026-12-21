/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OutwardEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}


def Pattern.Wide (P : Pattern C) (K : ℝ) :=
  C.Cheap K ∧ C.Room K 2 ∧ C.Room K P.spread

lemma Fan.wide (H : Fan F X) :
    ∀ᶠ K : ℝ in atTop, ∀ (V : View H) (C : Lens V) (P : Pattern C), P.Wide K :=
  eventually_all.mpr fun V => eventually_all.mpr fun C => eventually_all.mpr fun P => by
    filter_upwards [C.cheap,C.room 2,C.room P.spread] with K h g u
    exact ⟨h,g,u⟩

end FastSector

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

lemma classify (D₀ : h.Split P g) (hw : P.Wide K) (hs : l+eventSpace m 3 ≤ r) :
    P.Quiet ∧ P.key ≠ 0 ∧ C.ε < 0 := by
  have he : 4 ≤ eventSpace m 3 := by
    unfold eventSpace spaced
    exact Nat.le_mul_of_pos_left 4 (Nat.succ_pos _)
  have ha := W.quiet A (by omega) hw.1
  have hp := W.nonzero A D₀ ha hw.2.1 (by omega)
  refine ⟨ha,hp,C.ε_ne.lt_or_gt.resolve_right ?_⟩
  exact fun hn => W.outward_impossible A D₀ ha hw.2.1 hn hp hw.2.2 hs
end Clear

theorem Zone.decreasing (Z : h.Zone P l r) (A : f.Scene b α μ R k)
    (D₀ : ∀ g : Fin B, l ≤ g.val → g.val < r → h.Split P g)
    (hw : P.Wide K) (hb : spaced 20 (eventSpace m 3) ≤ B) :
    P.Quiet ∧ P.key ≠ 0 ∧ C.ε < 0 := by
  let g : Fin B := ⟨l,Z.order.trans_le Z.bound⟩
  obtain ⟨c,hc⟩ := Z.clear A (g := g) le_rfl Z.order hb
  exact hc.classify A (D₀ g le_rfl Z.order) hw le_rfl

end Node
end Hierarchy.Family

end STLC3
