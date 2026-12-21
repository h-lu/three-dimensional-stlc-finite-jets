/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BalancePortion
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


variable {x z : Fin n} {τ' : Bool} 

lemma Thread.transit (J : h.Thread P g l r τ j j') (U : Spot → Spot → Prop)
    (leg : ∀ y, h.Play P g l r τ y → y ∈ Icc j j' → U (f.spot C y 0) (f.spot C y 1))
    (step : ∀ x z, x ∈ Icc j j' → z ∈ Icc j j' → h.Play P g l r τ x →
      h.Play P g l r τ z → x < z → Gap f P x z → U (f.spot C x 1) (f.spot C z 0))
    (combine : ∀ S D E, U S D → U D E → U S E) : U (f.spot C j 0) (f.spot C j' 1) := by
  have hf := leg _ J.start (left_mem_Icc.mpr J.order)
  rcases J.order.eq_or_lt with rfl|he
  · exact hf
  apply combine _ _ _ hf
  refine combine _ _ _ ?_ (leg _ J.stop (right_mem_Icc.mpr J.order))
  refine J.chain (fun u v => U (f.spot C u 1) (f.spot C v 0)) he step ?_
  intro x y z hx hz hy _ hp _ hu hv
  exact combine _ _ _ (combine _ _ _ hu (leg _ hp ⟨hx.1.trans hy.1.le,hy.2.le.trans hz.2⟩)) hv

namespace Clear
variable (W : h.Clear P g l r) (A : f.Scene b α μ R k) {M : Value tiny}
include W A

lemma profile_between (hn : 0 < C.ε) (J : h.Thread P g l r false j j')
    (hs : (f.spot C j 0).FullProfile P (h.groupCharge g) M)
    (hd : (f.spot C j' 1).FullProfile P (h.groupCharge g) M)
    (hy : h.Play P g l r false y) (he : y ∈ Icc j j') (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C y ρ).FullProfile P (h.groupCharge g) M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hf := J.piece (left_mem_Icc.mpr J.order) he he.1 J.start hy
  have hl := J.piece he (right_mem_Icc.mpr J.order) he.2 hy J.stop
  exact hs.between hd (W.v_fall A hn hf h₀ hρ (fun _ => hρ.1)).2
    (W.v_fall A hn hl hρ h₁ (fun _ => hρ.2)).2 (W.v_fixed A hf h₀ hρ).lower

end Clear
end Node
end Hierarchy.Family

end STLC3
