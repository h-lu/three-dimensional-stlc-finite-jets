/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortIncrease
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


lemma Spot.Charged.tall (h : S.Charged P i false T) (ht : T*S.x ≪ₐ T*C.l₀ i S) :
    0 < V.height i := by
  have he := h.x_order.gt (h.l_order h.valid h.member) (ht.remove_left h.pos.ne')
  by_contra hn
  rw [Nat.eq_zero_of_not_pos hn,Nat.cast_zero,zero_mul,sub_zero] at he
  exact he.not_ge h.order_lt.le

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


structure Increase (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B)
    (l r L : ℕ) (Δ : Finset ℝ) (x j j' z : Fin n) : Prop
    extends h.Comparison P g l r L Δ x j j' z where
  positive : 0 < P.a
  vanishes : P.B (i x) = 0
  rises : 0 < P.B (i z)
  drop : (f.spot C z 0).x ≪ₐ (f.spot C x 1).x
  prior : ∃ y, h.Cell g l r y ∧ y < x ∧ (f.spot C x 1).x ≪ₐ (f.spot C y 1).x

namespace Increase
variable (W : h.Increase P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W A

lemma prior_cost (U : h.Reads g J) (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    f.slotCharge x*(f.spot C x 1).x ≪ₐ M := by
  obtain ⟨y,hy,he,hd⟩ := W.prior
  exact W.negligible A U hy he.le (right_mem_Icc.mpr zero_le_one) hs hd

lemma positive_end (U' : h.Reads g L₀) :
    0 < L₀.amount (f.spot C z 0) ∧ L₀.amount (f.spot C z 0) ≍ₐ P.G (f.spot C z 0) := by
  have hh := scalar_factor W.rises.ne' (P.G (f.spot C z 0))
  have he : L₀.amount (f.spot C z 0) ∼ₐ scalar tiny (P.B (i z))*P.G (f.spot C z 0) :=
    ((W.small U').common (W.final A).toReport W.right.mem).trans hh.2
  exact ⟨he.pos (mul_pos (scalar_pos.mpr W.rises) W.gs_pos),he.size.trans hh⟩

end Increase
end Node
end Hierarchy.Family

end STLC3
