/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowReport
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


structure Zone (h : f.Node a I) (P : FastSector.Pattern C) (l r : ℕ) : Prop where
  order : l < r
  bound : r ≤ B
  valid : P.Valid
  members : ∀ d ∈ P.roles, d.1 ∈ I
  move : h.Movement C l r
  point : ∀ j, h.Present l r j → ∀ ρ ∈ Icc (0:ℝ) 1, (f.spot C j ρ).Report P
  other : ∀ j, h.Present l r j → Resting P (i j) → (f.leg C j).SClass V (i j)

namespace Zone
variable (Z : h.Zone P l r)
include Z

lemma restrict {c e : ℕ} (hl : l ≤ c) (he : e ≤ r) (hc : c < e) : h.Zone P c e := by
  refine ⟨hc,he.trans Z.bound,Z.valid,Z.members,⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun _ hj => Z.move.active _ (hj.extend hl he)
  · exact fun _ hj => Z.move.level _ (hj.extend hl he)
  · exact fun _ hj => Z.move.classes _ (hj.extend hl he)
  · exact fun _ hj => Z.point _ (hj.extend hl he)
  exact fun _ hj => Z.other _ (hj.extend hl he)

lemma radial (hj : h.Present l r j) (hi : (i j,true) ∈ P.roles) :
    (f.leg C j).HClass V (i j) :=
  Spot.Radial.leg fun _ hρ => (Z.point _ hj _ hρ).horizontal hi

lemma lateral (hj : h.Present l r j) (hi : (i j,false) ∈ P.roles) :
    (f.leg C j).VClass V (i j) (V.height (i j)) :=
  Spot.Lateral.leg fun _ hρ => (Z.point _ hj _ hρ).lateral hi

end Zone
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

namespace SeparatedPowers
variable (U : h.SeparatedPowers V Ξ l r) (W : h.Stable V Ξ l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X)
    (ht : H.tracePowers ⊆ Ξ) (hp : C.flip = V.sy)
include U W

include A hc hr ht

theorem zone (hs : l + 3 ≤ r) :
    ∃ (C : Lens V) (P : FastSector.Pattern C), h.Zone P (l+1) (r-1) := by
  obtain ⟨d,hd⟩ := U.vertical
  let C : Lens V := ⟨V.sy,d⟩
  obtain ⟨P,hh,he⟩ := U.select W ht C
  have hm : (C.carrier,false) ∈ P.roles := hh.symm ▸ role_v.mpr hd
  let g : Fin B := ⟨l+1,by have := W.bound; omega⟩
  obtain ⟨x,_⟩ := h.letter g hd.1
  have hj := Present.index (h := h) x (l := l+1) (r := r-1) le_rfl (by dsimp [g]; omega)
  refine ⟨C,P,by omega,(Nat.sub_le _ _).trans W.bound,U.valid W A hc hr rfl hh hj hm,?_,
    U.movement W.toWindow A hc hr rfl,?_,?_⟩
  · intro e hn
    rw [hh] at hn
    exact hn.1
  · exact fun _ hy _ hρ => U.report W A ht rfl hh he (hy.extend (Nat.le_succ _) (Nat.sub_le _ _)) hρ
  exact fun _ hy => U.remaining W rfl hh (hy.extend (Nat.le_succ _) (Nat.sub_le _ _))

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
