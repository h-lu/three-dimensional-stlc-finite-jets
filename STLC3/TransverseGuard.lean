/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransverseAdvance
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

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i false M T)
include L

variable {N : Value tiny}

lemma forward_bound (hn : C.ε < 0) (hb : (D.spot 0).VBound P i T N)
    (hu : u ∈ Icc (0:ℝ) 1) : (D.spot u).VBound P i T N := by
  rcases hu.1.eq_or_lt with rfl|hl
  · exact hb
  rcases hu.2.eq_or_lt with rfl|hr
  · exact L.upper hu (fun _ hw => below (L.basic _ hw).yp.le (L.y_rises hn hw).2)
      (left_mem_Icc.mpr zero_le_one) hb
  exact L.interior ⟨hl,hr⟩ (left_mem_Icc.mpr zero_le_one) hb

lemma backward_bound (hn : 0 < C.ε) (hb : (D.spot 1).VBound P i T N)
    (hu : u ∈ Icc (0:ℝ) 1) : (D.spot u).VBound P i T N := by
  rcases hu.2.eq_or_lt with rfl|hr
  · exact hb
  rcases hu.1.eq_or_lt with rfl|hl
  · exact L.upper hu (fun _ hw => below (L.basic _ hw).yp.le (L.y_falls hn hw).2)
      (right_mem_Icc.mpr zero_le_one) hb
  exact L.interior ⟨hl,hr⟩ (right_mem_Icc.mpr zero_le_one) hb

end Phase
end Leg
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


def Guard (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (j : Fin n) :=
  ∀ ρ ∈ Icc (0:ℝ) 1, (f.spot C j ρ).VBound P (i j) (f.slotCharge j) (h.groupCharge g)

end Node
end Hierarchy.Family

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


lemma forward_guard (hn : C.ε < 0) (J : h.Thread P g l r false j j') :
    h.Guard P g j → h.Guard P g j' := by
  rcases J.order.eq_or_lt with rfl|he
  · exact id
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine J.chain (fun x y => h.Guard P g x → h.Guard P g y) he ?_
    (fun _ _ _ _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁)
  intro x y _ _ hx hy hxy hh hg
  have he' := (W.cross A hx.cell hy.cell ⟨hxy,hx.active,hy.active,hh⟩).1
  exact fun _ hρ => (W.phase A hy.cell hy.mem).forward_bound hn
    ((hg _ h₁).next (W.charged A hy.cell hy.mem h₀) he') hρ

lemma backward_guard (hn : 0 < C.ε) (J : h.Thread P g l r false j j') :
    h.Guard P g j' → h.Guard P g j := by
  rcases J.order.eq_or_lt with rfl|he
  · exact id
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine J.chain (fun x y => h.Guard P g y → h.Guard P g x) he ?_
    (fun _ _ _ _ _ _ _ _ _ h₁ h₂ => h₁ ∘ h₂)
  intro x y _ _ hx hy hxy hh hg
  have he' := (W.cross_back A hx.cell hy.cell ⟨hxy,hx.active,hy.active,hh⟩).1
  exact fun _ hρ => (W.phase A hx.cell hx.mem).backward_bound hn
    ((hg _ h₀).next (W.charged A hx.cell hx.mem h₁) he') hρ

end Clear
end Node
end Hierarchy.Family

end STLC3
