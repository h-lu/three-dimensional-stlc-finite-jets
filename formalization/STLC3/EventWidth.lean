/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EventDuration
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}


lemma Charged.short_order (h : S.Charged P i false T) (he : S.x ≪ₐ C.l₀ i S) :
    0 < V.height i := by
  by_contra! hn
  have hh := (h.valid.l_size h.member S).1
  rw [Nat.eq_zero_of_le_zero hn,pow_zero,div_one] at hh
  exact he.not_ge (mul_ne_zero_iff.mp (mul_pos h.pos h.positive).ne').2
    (hh.trans h.narrow.weak)

lemma width_of_unit (hs : S.Basic) (hd : D.Basic)
    (hv : P.Valid) (hi : (i,false) ∈ P.roles)
    (hx : S.x ≲ₐ D.x) (he : C.l₀ i S ≲ₐ C.l₀ i D) :
    S.y ≲ₐ D.y := by
  have hy := ((hv.l_size hi S).2.trans he).trans (hv.l_size hi D).1
  have hu := hy.mul (hx.pow (V.height i))
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ hs.xp.ne'),div_mul_cancel₀ _ (pow_ne_zero _ hd.xp.ne')] at hu

end Spot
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

variable {x z : Fin n}

omit A in
lemma event_width (hn : 0 < C.ε) (hj : h.Event P g l r j) (hy : h.Event P g l r y)
    (he : j ≤ y) (hl : i j = i y) (hd : eventSize f C j ≲ₐ eventSize f C y) :
    (f.spot C j 1).y ≲ₐ (f.spot C y 1).y := by
  rcases he.eq_or_lt with rfl|he
  · exact same _
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hp := W.follows hj.cell hy.cell he h₁ h₁
  rw [eventSize,eventSize,← hl] at hd
  exact Spot.width_of_unit (W.point hj.cell h₁).toBasic
    (W.point hy.cell h₁).toBasic W.zone.valid hj.mem (hp.sx hn).weak hd
end Clear
end Node
end Hierarchy.Family

end STLC3
