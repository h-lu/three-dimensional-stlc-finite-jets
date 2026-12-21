/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EventArray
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

variable {u₀ v₀ : Fin n} {p₀ : Fin 44 → Fin n}

include hp in
theorem event_limit (ho : StrictMono p₀) (he : ∀ t, h.Event P g l r (p₀ t))
    (hi : ∀ s t, i (p₀ s) = i (p₀ t))
    (hh : ∀ s t, s < t → ∃ j, h.Play P g l r true j ∧ j ∈ Ioo (p₀ s) (p₀ t)) :
    False := by
  have hw := W.event_same A ha hk hn ho he hi
  let e : Fin 21 → Fin 44 := fun t => ⟨t.val+22,by omega⟩
  have hl : Function.Injective e := by
    intro s t h
    exact Fin.ext (Nat.add_right_cancel (show s.val+22 = t.val+22 from congrArg (@Fin.val 44) h))
  have hlo (t) : 21 < e t := by change 21 < t.val+22; omega
  have hhi (t) : e t < 43 := by change t.val+22 < 43; omega
  refine W.event_array A hk (he 43) (p₀ ∘ e) (ho.injective.comp hl)
    (fun t => he (e t)) ?_ ?_
  · exact fun t => W.event_decreasing hn (he (e t)) (he 43) (ho (hhi t)).le (hi _ _)
  intro t
  obtain ⟨s,hs,hs₁,hs₂⟩ := hh _ _ (hlo t)
  obtain ⟨u,hu,hu₁,hu₂⟩ := hh _ _ (hhi t)
  obtain ⟨x,j,j',z,J,hy,hx,hz⟩ := (he (e t)).toPlay.enclose hs hu hs₂ hu₁
  have ht := W.short_between A D₀ ha hk hn hp J (he (e t)) hy (he 21) (he 43)
    ((hs₁.trans_le hx).trans J.before) ((J.after.trans_le hz).trans hu₂) (hi _ _) hw
  exact ht.trans ((W.event_decreasing hn (he 21) (he (e t)) (ho (hlo t)).le (hi _ _)).trans hw)

end Clear
end Node
end Hierarchy.Family

end STLC3
