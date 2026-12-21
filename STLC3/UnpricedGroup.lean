/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OrderExclusion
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


theorem Zone.off_table (Z : h.Zone P l r) (A : f.Scene b α μ R k) (hn : C.ε < 0)
    (hs : l+spaced Δ.card 1 ≤ r) :
    ∃ g : Fin B, l ≤ g.val ∧ g.val < r ∧ h.OffTable C g Δ := by
  let Q (c : ℕ) (s : ℝ) := ∃ (g : Fin B) (j : Fin n) (ρ : ℝ), g.val = c ∧
    h.Present g.val (g.val+1) j ∧ ρ ∈ Icc (0:ℝ) 1 ∧
    priceOrder (h.groupCharge g) = s*(f.spot C j ρ).ordX
  have hd (c e) (hl : l ≤ c) (hm : c+1 < e) (hr : e+1 ≤ r)
      (s) (hc : Q c s) (he : Q e s) : False := by
    obtain ⟨g,j,ρ,rfl,hj,hρ,hj'⟩ := hc
    obtain ⟨p,y,σ,rfl,hy,hσ,hy'⟩ := he
    exact Z.single_order A hn hl hr (show g < p by omega) hj hy hρ hσ hj' hy'
  obtain ⟨c,hl,hr,hc⟩ := spaced_avoid Δ le_rfl 1 hs Q hd
  let g : Fin B := ⟨c,Nat.lt_of_lt_of_le hr Z.bound⟩
  exact ⟨g,hl,hr,fun j hj ρ hρ s hd he => hc s ⟨g,j,ρ,rfl,hj,hρ,he⟩ hd⟩

lemma OffTable.linear (U : h.OffTable C g Δ)
    (A : f.Scene b α μ R k) (Z : h.Zone P g.val (g.val+1))
    (hj : h.Present g.val (g.val+1) j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hp : P.key ≠ 0) (hd : (d,false) ∈ P.roles) (hb : P.b = 1)
    (ht : (P.a:ℝ)+V.height d ∈ Δ) :
    ¬ f.slotCharge j*C.l₀ d (f.spot C j ρ) ≍ₐ P.G (f.spot C j ρ) := by
  intro he
  have hq := (Z.point _ hj _ hρ).toBasic.orderL Z.valid hd hp (A.slot_order j) he
  rw [hb,Nat.cast_one,sub_self,zero_mul,add_zero] at hq
  exact U.slot hj hρ ht hq

end Node
end Hierarchy.Family

end STLC3
