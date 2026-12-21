/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoordinateOrder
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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {x z : Fin n}
variable {σ : ℝ}

omit A in
lemma follows (hj : h.Cell g l r j) (hj' : h.Cell g l r j') (he : j < j')
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Trend (f.spot C j' σ) C :=
  W.zone.trend (hj.present W.bound) (hj'.present W.bound) he hρ hσ

lemma v_middle (J : h.Thread P g l r false j j') (he : j < j') :
    (f.spot C j 1).x ∼ₐ (f.spot C j' 0).x := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine J.chain (fun u v => (f.spot C u 1).x ∼ₐ (f.spot C v 0).x) he ?_ ?_
  · intro u v _ _ hu hv hlt hh
    exact (W.cross A hu.cell hv.cell ⟨hlt,hu.active,hv.active,hh⟩).1.radial
  intro u w v _ _ _ _ hw _ hx hy
  exact (hx.trans ((W.phase A hw.cell hw.mem).fix_x h₀ h₁)).trans hy

lemma v_fixed (J : h.Thread P g l r false j j') (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hσ : σ ∈ Icc (0:ℝ) 1) : (f.spot C j ρ).x ∼ₐ (f.spot C j' σ).x := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have L := W.phase A J.start.cell J.start.mem
  rcases J.order.eq_or_lt with rfl|he
  · exact L.fix_x hρ hσ
  exact ((L.fix_x hρ h₁).trans (W.v_middle A J he)).trans
    ((W.phase A J.stop.cell J.stop.mem).fix_x h₀ hσ)

lemma v_fall (hn : 0 < C.ε) (J : h.Thread P g l r false j j')
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1) (hu : j = j' → ρ ≤ σ) :
    Under (f.spot C j' σ).y (f.spot C j ρ).y ∧ P.G (f.spot C j' σ) ≲ₐ P.G (f.spot C j ρ) := by
  have hh : (f.spot C j ρ).Trend (f.spot C j' σ) C := by
    rcases J.order.eq_or_lt with rfl|he
    · exact W.zone.direction (J.start.cell.present W.bound) hρ hσ (hu rfl)
    exact W.follows J.start.cell J.stop.cell he hρ hσ
  exact ⟨hh.sy hn,P.level (W.point J.stop.cell hσ).toBasic (W.point J.start.cell hρ).toBasic
    (W.v_fixed A J hρ hσ).symm (hh.sy hn).weak⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
