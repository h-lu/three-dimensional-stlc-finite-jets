/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeTorque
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

lemma role_chain (hj : h.Play P g l r (!τ) j) (hj' : h.Play P g l r (!τ) j')
    (U : Fin n → Fin n → Prop) (hlt : j < j')
    (step : ∀ x z, x ∈ Icc j j' → z ∈ Icc j j' → h.Play P g l r (!τ) x →
      h.Play P g l r (!τ) z → x < z →
        (Gap f P x z ∨ ∃ u v, h.Complete P g l r τ x u v z) → U x z)
    (combine : ∀ x y z, x ∈ Icc j j' → z ∈ Icc j j' → y ∈ Ioo x z →
      h.Play P g l r (!τ) x → h.Play P g l r (!τ) y → h.Play P g l r (!τ) z →
      U x y → U y z → U x z) : U j j' := by
  let Q := fun x z => h.Play P g l r (!τ) x → h.Play P g l r (!τ) z → U x z
  suffices Q j j' from this hj hj'
  refine interval_induction Q _ _ ?_ hlt
  intro x z hx hz he ih hf hg
  by_cases hh : ∃ y ∈ Ioo x z, h.Play P g l r (!τ) y
  · obtain ⟨y,hy,hm⟩ := hh
    exact combine _ _ _ hx hz hy hf hm hg ((ih _ hy).1 hf hm) ((ih _ hy).2 hm hg)
  apply step x z hx hz hf hg he
  by_cases hgap : Gap f P x z
  · exact .inl hgap
  unfold Gap at hgap
  push Not at hgap
  obtain ⟨y,hy,hl,hn⟩ := hgap
  have hc := hf.cell.between hg.cell ⟨hy.1.le,hy.2.le⟩ hl
  have hm : h.Play P g l r τ y := ⟨hc,(role_or hn τ).resolve_right fun h =>
    hh ⟨y,hy,hc,h⟩⟩
  obtain ⟨u,v,w,q,J,_,hu,hq⟩ := hm.enclose hf hg hy.1 hy.2
  obtain rfl : x = u := hu.eq_or_lt.resolve_right fun h =>
    hh ⟨u,⟨h,J.order.trans_le hq⟩,J.left⟩
  obtain rfl : q = z := hq.eq_or_lt.resolve_right fun h =>
    hh ⟨q,⟨J.order,h⟩,J.right⟩
  exact .inr ⟨v,w,J⟩

end Node
end Hierarchy.Family

end STLC3
