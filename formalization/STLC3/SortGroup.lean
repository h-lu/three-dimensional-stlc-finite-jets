/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortBounds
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


structure Sorting (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B)
    (l r L : ℕ) (Δ : Finset ℝ) : Prop extends h.Inward P g l r where
  bounds : H.Bounded L Δ
  off : h.OffTable C g Δ
  mesh : h.Grid C g l r L

structure Comparison (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B)
    (l r L : ℕ) (Δ : Finset ℝ) (x j j' z : Fin n) : Prop
    extends h.Sorting P g l r L Δ, h.Passage P g l r x j j' z

namespace Sorting
variable (W : h.Sorting P g l r L Δ)
include W

lemma shrink (hl : l ≤ c) (hr : e ≤ r) : h.Sorting P g c e L Δ :=
  ⟨W.toInward.shrink hl hr,W.bounds,W.off,W.mesh.shrink hl hr⟩

lemma data : P.Bounded L Δ := W.bounds V C P

lemma table : h.OffTable C g P.rates := fun j hj ρ hρ d hd =>
  W.off j hj ρ hρ d (W.data.rates hd)

lemma individual_linear (hj : h.Play P g l r false x) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (A : f.Scene b α μ R k) (hb : J.b = 1)
    (he : J.amount (f.spot C x ρ) ≍ₐ f.slotCharge x*C.l₀ (i x) (f.spot C x ρ)) : False := by
  have hs := W.charged A hj.cell hj.mem hρ
  have ht : 0 < f.slotCharge x*C.l₀ (i x) (f.spot C x ρ) := mul_pos hs.pos hs.positive
  have hh := (J.order hs (he.ne ht.ne')).eq
    ((A.slot_order x).mul (hs.l_order hs.valid hs.member)) he
  apply W.off.slot (hj.cell.present W.bound) hρ (W.data.extra _ J)
  rw [Individual.degree,hb,Nat.cast_one] at hh
  linarith

lemma compare (U : h.Alignment P g d₀ P') (Z : h.Passage P' g l r x j j' z)
    (hk : (C.pivot d₀).Room K 2) :
    h.Comparison P' g l r L Δ x j j' z :=
  { Z, U.inward W.toInward Z hk with
    bounds := W.bounds
    off := U.table W.off
    mesh := U.grid W.bound W.mesh }

end Sorting
end Node
end Hierarchy.Family

end STLC3
