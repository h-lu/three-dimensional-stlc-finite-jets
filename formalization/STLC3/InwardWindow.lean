/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CostlyEnds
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



structure Inward (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) :
    Prop extends h.Clear P g l r where
  split : h.Split P g
  quiet : P.Quiet
  room : C.Room K 2
  neg : C.ε < 0
  nonzero : P.key ≠ 0
  costly : h.Costly P g l r

namespace Inward
variable (W : h.Inward P g l r) (A : f.Scene b α μ R k)
    {x z : Fin n} {M : Value tiny}
include W

lemma shrink (hl : l ≤ c) (hr : e ≤ r) : h.Inward P g c e :=
  ⟨W.toClear.shrink hl hr,W.split,W.quiet,W.room,W.neg,W.nonzero,W.costly.shrink hl hr⟩

lemma degree : 0 < P.b := W.quiet.degree W.zone.valid W.nonzero

include A

lemma entry_minor (hx : h.Play P g l r true x) (hj : h.Play P g l r false j)
    (he : x < j) (hh : Gap f P x j)
    (hg : P.G (f.spot C j 0) ≲ₐ M) (hl : f.slotCharge j*C.l₀ (i j) (f.spot C j 0) ≲ₐ M) :
    h.groupCharge g*(f.spot C j 0).x ≪ₐ M := by
  apply smaller
  intro hr
  have hw := W.entry_estimate A W.quiet hx hj he hh (hg.trans hr) (same _) (hl.trans hr)
  have ht := W.turn_out A hx.cell hj.cell hx.mem hj.mem he hh
  have hu := ht.close.radial.lower.mul_left (h.groupCharge g)
  exact W.costly _ hx.cell (((ht.close.profile P).upper.trans (hg.trans hr)).trans hu)
    (hw.1.trans hu)

lemma exit_minor (hj : h.Play P g l r false j) (hz : h.Play P g l r true z)
    (he : j < z) (hh : Gap f P j z)
    (hg : P.G (f.spot C j 1) ≲ₐ M) (hl : f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ M) :
    h.groupCharge g*(f.spot C j 1).x ≪ₐ M := by
  apply smaller
  intro hr
  have hw := W.exit_estimate A W.quiet hj hz he hh (hg.trans hr) (same _) (hl.trans hr)
  exact W.costly _ hj.cell (hg.trans hr) hw.1

end Inward
end Node
end Hierarchy.Family

end STLC3
