/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseExtraction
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

structure Fan.Ample (H : Fan F X) (L : ℕ) (K : ℝ) : Prop where
  wide : ∀ (V : View H) (C : Lens V) (P : Pattern C), P.Wide K
  spread : ∀ (V : View H) (C : Lens V) (P : Pattern C), P.Spread K L
  econ : H.Economical K

lemma Fan.ample (H : Fan F X) (L : ℕ) : ∀ᶠ K in atTop, H.Ample L K := by
  filter_upwards [H.wide,H.spread L,H.economical] with K hw hs he
  exact ⟨hw,hs,he⟩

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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

lemma Complete.extend (J : h.Complete P g l r τ x j j' z) (hl : c ≤ l) (hr : r ≤ e) :
    h.Complete P g c e τ x j j' z :=
  ⟨J.left.extend hl hr,J.right.extend hl hr,
    ⟨J.path.start.extend hl hr,J.path.stop.extend hl hr,J.path.order,J.path.inside⟩,
    J.before,J.after,J.first,J.last⟩

def Decreases (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) :=
  ∀ x j j' z, h.Complete P g l r true x j j' z → P.B (i z) ≤ P.B (i x)

def riseSpace (m N : ℕ) := spaced (2 * Fintype.card (Label m × Label m)) (N+3)

lemma Comparison.after_drop (W : h.Comparison P g l r L Δ x j j' z)
    (A : f.Scene b α μ R k) (hk : P.Spread K L) (hi : P.B (i x) < P.B (i z))
    {z₀ : Fin n} (W₀ : h.Comparison P g l r L Δ y j₀ j₁ z₀)
    (hi₀ : P.B (i y) < P.B (i z₀)) (he : z₀ < x) : h.Rise P g l r x j j' z := by
  obtain ⟨ha,hv,hr,hd⟩ := W.increase A hk hi
  have hd₀ := (W₀.increase A hk hi₀).2.2.2
  have hh := ((W.follows W₀.right.cell W.left.cell he (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)).dx W.neg).weak
  have H₀ : h.Increase P g l r L Δ x j j' z :=
    ⟨W,ha,hv,hr,hd,y,W₀.left.cell,W₀.complete.order.trans he,hh.faint hd₀⟩
  exact H₀.rise A

lemma Sorting.pivot_rise (W : h.Sorting P g l r L Δ) (hk : H.Ample L K)
    (U : h.Alignment P g d₀ P') (Z : h.Clear P' g l r) (hn : (C.pivot d₀).ε < 0)
    (J : h.Complete P g l r true x j j' z) (hj : i j = d₀.val)
    (hi : P.B (i x) < P.B (i z)) :
    h.Comparison P' g l r L Δ x j j' z ∧ P'.B (i x) < P'.B (i z) :=
  ⟨W.compare U ⟨Z,hn,U.complete J,hj,U.first⟩ (hk.wide _ _ P').2.1,
    (U.sample W.toClear J.left.cell).increasing W.nonzero J.left.mem J.right.mem hi⟩

end Node
end Hierarchy.Family

end STLC3
