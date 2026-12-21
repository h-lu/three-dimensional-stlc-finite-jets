/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BetweenEvents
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

omit D₀ ha hn in
lemma event_array (hj : h.Event P g l r j) (q : Fin 21 → Fin n)
    (hq : Function.Injective q) (he : ∀ t, h.Event P g l r (q t))
    (hu : ∀ t, eventSize f C j ≲ₐ eventSize f C (q t))
    (ht : ∀ t, f.span (q t) ≪ₐ eventSize f C j) : False := by
  let S := Finset.univ.image q
  have hh : eventSize f C j ≤ 1 := (le_abs_self _).trans ((W.event_small hj).lt one_pos).le
  have hb := W.event_count A hk S (W.event_pos hj) hh
    (by rintro _ hy; obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy; exact he t)
    (by rintro _ hy; obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy; exact hu t)
    (by rintro _ hy; obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy; exact ht t)
  simp [S,Finset.card_image_of_injective _ hq] at hb

variable (ho : StrictMono p₀) (he : ∀ t, h.Event P g l r (p₀ t))
    (hi : ∀ s t, i (p₀ s) = i (p₀ t))
include ho he hi

omit D₀ in
lemma event_same : eventSize f C (p₀ 21) ≲ₐ eventSize f C (p₀ 43) := by
  by_contra hd
  let e : Fin 21 → Fin 44 := fun t => ⟨t.val,by omega⟩
  have hl : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val 44) h)
  refine W.event_array A hk (he 21) (p₀ ∘ e) (ho.injective.comp hl)
    (fun t => he (e t)) ?_ ?_
  · intro t
    exact W.event_decreasing hn (he (e t)) (he 21) (ho.monotone
      (show e t ≤ 21 by change t.val ≤ 21; omega)) (hi _ _)
  intro t
  exact (W.event_duration A ha hk hn (he 43) (he (e t)).cell (ho.monotone
    (show e t ≤ 43 by change t.val ≤ 43; omega))).faint (smaller hd)

end Clear
end Node
end Hierarchy.Family

end STLC3
