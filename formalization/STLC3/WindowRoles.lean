/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpotReport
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

def roles (h : f.Node a I) (V : View H) (l r : ℕ) : Set (Label m × Bool) :=
  {d | d.1 ∈ I ∧ ∀ Q, h.Inside l r Q →
    if d.2 then V.Horizontal d.1 Q else V.Vertical d.1 Q}

lemma role_h : (d,true) ∈ h.roles V l r ↔ d ∈ I ∧ ∀ Q, h.Inside l r Q → V.Horizontal d Q := Iff.rfl
lemma role_v : (d,false) ∈ h.roles V l r ↔ d ∈ I ∧ ∀ Q, h.Inside l r Q → V.Vertical d Q := Iff.rfl

lemma actual_role (W : h.Window V l r) (hp : C.flip = V.sy)
    (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) {e : Label m × Bool}
    (hd : e ∈ h.roles V l r) : (f.spot C j ρ).Role V e := by
  have hq := hj.slice W.bound hρ
  rcases e with ⟨d,_|_⟩
  · have he := (role_v.mp hd).2 _ hq
    obtain ⟨n,ho⟩ := V.vertical_finite (W.width_pos hq).ne' he
    change (f.spot C j ρ).Lateral V d
    rw [Spot.Lateral,Record.x,Record.y f hp,V.height_eq ho]
    refine ⟨ho,?_⟩
    rcases he with ⟨_,hy⟩|⟨hi,hy⟩
    · rw [V.size_fin ho] at hy
      exact ⟨hy.trans ((V.rad_small hq.limit).bounded _).weak,fun _ => hy⟩
    rw [V.size_fin ho] at hy
    exact ⟨hy,fun hn => (hn hi).elim⟩
  change (f.spot C j ρ).Radial V d
  rw [Spot.Radial,Spot.size,Record.x,Record.y f hp]
  exact (role_h.mp hd).2 _ hq

def Resting (P : FastSector.Pattern C) (d : Label m) :=
  (d,true) ∉ P.roles ∧ (d,false) ∉ P.roles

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


include hp in
lemma remaining (hh : P.roles = h.roles V l r) (hj : h.Present l r j)
    (he : Resting P (i j)) : (f.leg C j).SClass V (i j) := by
  have hm := hj.label W.bound
  rcases U.classes _ hm with ha|ha|ha
  · exact (he.1 (hh.symm ▸ role_h.mpr ⟨hm,ha⟩)).elim
  · exact (he.2 (hh.symm ▸ role_v.mpr ⟨hm,ha⟩)).elim
  exact of_slow W.toWindow hp hj ha

include ht in
lemma select (C : Lens V) :
    ∃ P : FastSector.Pattern C, P.roles = h.roles V l r ∧
      ∀ Q, h.Inside l r Q → P.Leads (V.rad Q) (V.width Q) := by
  by_cases he : (C.joint (h.roles V l r)).Nonempty
  · obtain ⟨e,hm,hh⟩ := W.monomial U.between ((C.joint_subset _).trans ht) he
    exact ⟨⟨_,e,.inl hm⟩,rfl,fun _ hq => .inl (hh _ hq)⟩
  exact ⟨⟨_,0,.inr ⟨rfl,he⟩⟩,rfl,fun _ _ => .inr he⟩

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
