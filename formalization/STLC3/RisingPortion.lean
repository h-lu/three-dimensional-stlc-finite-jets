/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardSigns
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

variable {N a b : Value tiny} {E : Spot}


lemma Joint.read_eq (h : S.Joint D P i j T M N)
    (hr : N*S.x ≲ₐ P.G S) (ht : T*C.l₀ i S ≪ₐ P.G S)
    (hm : M*C.l₀ j D ≪ₐ P.G S) (hp : P.key ≠ 0) : P.B i = P.B j := by
  have he := h.equation (same _) hr ht.weak
  rw [add_sub_add_comm] at he
  have hh := he.sub (ht.sub hm)
  rw [add_sub_cancel_right,← sub_mul] at hh
  by_contra hn
  have hf := (scalar_factor (sub_ne_zero.mpr hn) (P.G S)).2.faint hh
  exact unit_of_ne (P.positive hp h.left.toBasic).ne' hf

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
variable {σ : ℝ}

lemma v_rise (hn : C.ε < 0) (J : h.Thread P g l r false j j')
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1) (hu : j = j' → ρ ≤ σ) :
    Under (f.spot C j ρ).y (f.spot C j' σ).y ∧
      Under (P.G (f.spot C j ρ)) (P.G (f.spot C j' σ)) := by
  have hh : (f.spot C j ρ).Trend (f.spot C j' σ) C := by
    rcases J.order.eq_or_lt with rfl|he
    · exact W.zone.direction (J.start.cell.present W.bound) hρ hσ (hu rfl)
    exact W.follows J.start.cell J.stop.cell he hρ hσ
  exact ⟨hh.dy hn,Spot.profile_under (W.point J.stop.cell hσ).toBasic
    (W.point J.start.cell hρ).toBasic (W.v_fixed A J hρ hσ) (hh.dy hn) P⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
