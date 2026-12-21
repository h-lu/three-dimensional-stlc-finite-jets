/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CycleCells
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


structure Clear (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) : Prop where
  zone : h.Zone P g.val (g.val+1)
  bound : r ≤ B
  avoids : ∀ j, h.Cell g l r j → ¬ h.LightAt P g j

theorem Zone.clear (Z : h.Zone P l r) (A : f.Scene b α μ R k)
    (hl : l ≤ g.val) (hr : g.val < r) (hk : spaced 20 N ≤ B) :
    ∃ c, h.Clear P g c (c+N) := by
  classical
  let S := Finset.univ.filter fun j => h.LightAt P g j
  have he (j : Fin n) : j ∈ S ↔ h.LightAt P g j := by simp [S]
  have hd := Z.light_bound A hl hr S fun j => (he j).mp
  obtain ⟨c,_,hc,hc'⟩ := Cell.avoid h g S hd N (by simpa using hk : 0+spaced 20 N ≤ B)
  exact ⟨c,Z.restrict hl hr (Nat.lt_succ_self _),hc,
    fun j hj hu => hc' j hj ((he j).mpr hu)⟩

lemma Resting.excludes (hd : (d,τ) ∈ P.roles) : ¬ Resting P d := by
  cases τ
  · exact fun h => h.2 hd
  exact fun h => h.1 hd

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
include W


lemma shrink (hl : l ≤ c) (hr : e ≤ r) : h.Clear P g c e :=
  ⟨W.zone,hr.trans W.bound,fun j hj => W.avoids j (hj.extend hl hr)⟩

lemma pick (hd : (d,τ) ∈ P.roles) (_ht : l ≤ t) (hr : t < r) :
    ∃ j, h.Cell g t (t+1) j ∧ i j = d ∧ h.Selected j :=
  h.select g (hr.trans_le W.bound) (W.zone.members _ hd)

lemma point (hj : h.Cell g l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Report P :=
  W.zone.point _ (hj.present W.bound) _ hρ

lemma charge (hj : h.Cell g l r j) : f.slotCharge j ≍ₐ h.groupCharge g :=
  (hj.present W.bound).group_price

lemma heavy (hj : h.Cell g l r j) (hj' : h.Cell g l r j')
    (he : f.Adjoins j j') (hs : Resting P (i j) ↔ ¬Resting P (i j')) :
    h.groupCharge g ≪ₐ (f.spot C j 1).mass :=
  (W.charge hj).2.faint (smaller fun hh => W.avoids j hj
    ⟨hj.present W.bound,j',hj'.present W.bound,he,hs,hh⟩)

end Clear
end Node
end Hierarchy.Family

end STLC3
