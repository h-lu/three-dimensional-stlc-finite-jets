/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardWindow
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


namespace Inward
variable (W : h.Inward P g l r) (A : f.Scene b α μ R k)
    {x z : Fin n} {M : Value tiny}
include W A


lemma minor (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hg : P.G (f.spot C j ρ) ≲ₐ M) (hl : f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≲ₐ M) :
    h.groupCharge g*(f.spot C j ρ).x ≪ₐ M := by
  obtain ⟨x,u,hx,hu,J,he,hh⟩ := hj.start
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hv := W.v_rise A W.neg J h₀ hρ (fun _ => hρ.1)
  have hs := hv.2.weak.trans hg
  have hf := (W.v_fixed A J h₀ hρ).lower.mul_left (h.groupCharge g)
  apply smaller
  intro hm
  have hr := hm.trans hf
  have ht : f.slotCharge u*C.l₀ (i u) (f.spot C u 0) ≲ₐ h.groupCharge g*(f.spot C u 0).x := by
    have L := W.phase A hu.cell hu.mem
    rcases J.order.eq_or_lt with rfl|hu'
    · exact (L.cost_compare h₀ hρ hv.1.weak).trans (hl.trans hr)
    obtain ⟨v,hv',ha,huv,hg'⟩ := hu.toPlay.next hj.toPlay hu'
    have hw := J.play ⟨huv.le,hv'⟩ (ha.elim (fun h => h.cell.2) (fun h => h.cell.2))
      (ha.elim Play.active Play.active)
    have hd := (W.v_rise A W.neg J h₁ hρ (fun h => (hu'.ne h).elim)).2.weak
    have hb := W.joinL A W.room hu hw huv hg' (hd.trans (hg.trans hr))
      ((L.fix_x h₁ h₀).upper.mul_left _)
    exact (L.cost_compare h₀ h₁ (below (L.basic _ h₀).yp.le (L.y_rises W.neg h₁).1)).trans hb.1
  exact unit_of_ne (mul_pos (h.group_positive g) (W.point hu.cell h₀).xp).ne'
    (W.entry_minor A hx hu.toPlay he hh (hs.trans hr) ht)

end Inward
end Node
end Hierarchy.Family

end STLC3
