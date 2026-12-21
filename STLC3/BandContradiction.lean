/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RisingPortion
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
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : C.ε < 0)
include D₀ ha hk hn
variable (U : h.PriceBand P g l r) {x z : Fin n} {σ : ℝ}
include U

variable (hp : P.key ≠ 0) (hs : l+4 ≤ r)
include hp hs

omit ha in
lemma band_same (J : h.Complete P g l r false x j j' z)
    (hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ P.G (f.spot C j 0)) :
    P.B (i j) = P.B (i j') := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  rcases J.path.order.eq_or_lt with rfl|he
  · rfl
  refine J.path.chain (fun u v => P.B (i u) = P.B (i v)) he ?_
    (fun _ _ _ _ _ _ _ _ _ hu hv => hu.trans hv)
  intro u v hu _ hU hV hl hg
  have hw := W.joint A hk hU hV hl hg (.inl (W.guard A (J.centered hU hu)))
  have L := J.path.piece (left_mem_Icc.mpr J.path.order) hu hu.1 J.path.start hU
  have hh := (W.v_rise A hn L h₀ h₁ (fun _ => zero_le_one)).2.weak
  have ht := ((W.v_fixed A L h₀ h₁).lower.mul_left _).trans (hr.trans hh)
  exact hw.read_eq ht ((W.band_small A D₀ hk hn U hs hU h₁).trans ht)
    ((W.band_small A D₀ hk hn U hs hV h₀).trans ((hw.close.radial.lower.mul_left _).trans ht)) hp

lemma band_impossible : False := by
  obtain ⟨u,hu,_,_⟩ := W.selected W.zone.valid.carrier (by omega)
  obtain ⟨x,j,j',z,J,_⟩ := hu.complete
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := W.band_small A D₀ hk hn U hs J.path.start h₀
  have he := W.entry_estimate A ha J.left J.path.start J.before J.first
    (U.main _ J.start.cell _ h₀) (same _) ht.weak
  have he' := W.turn_out A J.left.cell J.start.cell J.left.mem J.start.mem J.before J.first
  obtain ⟨hpos,hr⟩ := Spot.entry_force (W.point J.start.cell h₀) W.zone.valid J.left.mem
    (f.slotCharge_pos _) (A.order_pos _) (W.radius_cost J.left _) ht (Spot.entry_neg hn he'.price he.2)
  have hm := W.band_small A D₀ hk hn U hs J.path.stop h₁
  have hf := W.exit_estimate A ha J.path.stop J.right J.after J.last
    (U.main _ J.stop.cell _ h₁) (same _) hm.weak
  have hf' := W.turn_in A J.stop.cell J.right.cell J.stop.mem J.right.mem J.after J.last
  have hneg := Spot.exit_force (W.point J.stop.cell h₁) W.zone.valid J.right.mem
    (f.slotCharge_pos _) (A.order_pos _) (W.radius_cost J.right _) hm
    (Spot.exit_neg hn hf'.price hf.2)
  rw [W.band_same A D₀ hk hn U hp hs J hr] at hpos
  exact hneg.not_ge hpos.le

end Clear
end Node
end Hierarchy.Family

end STLC3
