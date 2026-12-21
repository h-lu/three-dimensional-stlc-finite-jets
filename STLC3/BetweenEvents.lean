/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShortVertical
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

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn
variable (hp : P.key ≠ 0) {x z : Fin n} {σ : ℝ}

variable {u₀ v₀ : Fin n}

include hp in
lemma short_between (J : h.Complete P g l r false x j j' z)
    (hy : h.Event P g l r y) (he : y ∈ Icc j j')
    (hu : h.Event P g l r u₀) (hv : h.Event P g l r v₀)
    (hu' : u₀ < j) (hv' : j' < v₀) (hl : i u₀ = i v₀)
    (hw : eventSize f C u₀ ≲ₐ eventSize f C v₀) : f.span y ≪ₐ eventSize f C y := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hm := W.event_width hn hu hv ((hu'.trans_le J.path.order).trans hv').le hl hw
  have hb := J.path.piece (left_mem_Icc.mpr J.path.order) he he.1 J.path.start hy.toPlay
  have hf := J.path.piece he (right_mem_Icc.mpr J.path.order) he.2 hy.toPlay J.path.stop
  have hx := W.v_fixed A hb h₀ h₁
  have hx' := W.v_fixed A hf h₁ h₁
  have ha' := W.point hy.cell h₁
  have hs := W.point J.start.cell h₀
  have hd := W.point J.stop.cell h₁
  have hsu := ((W.follows hu.cell J.start.cell hu' h₁ h₀).sy hn).weak
  have hdv := ((W.follows J.stop.cell hv.cell hv' h₁ h₁).sy hn).weak
  have hsy := ((W.follows hy.cell hv.cell (he.2.trans_lt hv') h₁ h₁).sy hn).weak
  have hyd := ((W.follows hu.cell hy.cell (hu'.trans_le he.1) h₁ h₁).sy hn).weak
  have ha₀ := P.level hs.toBasic ha'.toBasic hx (hsu.trans (hm.trans hsy))
  have ha₁ := P.level ha'.toBasic hd.toBasic hx' (hyd.trans (hm.trans hdv))
  have hr := W.event_radius hy
  apply W.short_event A D₀ ha hk hn hp J _ _ hy he
    (M := f.slotCharge y*eventSize f C y)
  · exact ⟨⟨ha₀.trans hy.level.1,hy.level.2.trans (W.v_fall A hn hb h₀ h₁
      (fun _ => zero_le_one)).2⟩,(hx.upper.mul_left _).faint hr⟩
  exact ⟨⟨(W.v_fall A hn hf h₁ h₁ (fun _ => le_rfl)).2.trans hy.level.1,
    hy.level.2.trans ha₁⟩,(hx'.lower.mul_left _).faint hr⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
