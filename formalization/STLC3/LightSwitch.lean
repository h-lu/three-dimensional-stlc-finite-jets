/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RoleArea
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

namespace Spot
variable {S D : Spot}

variable {d e : Value tiny} 

variable {p : Label m × Bool} {P₀ : Pattern C}

lemma Report.feasible (h : S.Report P₀) (hv : P₀.Valid)
    (hn : X.vertex p.1 0 ≠ 0 → F.P (X.vertex p.1 0) ≠ 0)
    (ha : p ∈ P₀.roles) (hs : S.Passive V i)
    (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y) (hz : S.z ≲ₐ R)
    (hp : S.pay (C.vector p.1) ≲ₐ R) (hq : S.pay (C.vector i) ≲ₐ R) :
    S.Feasible (C.vector p.1) (C.vector i) R := by
  have he := h.role _ ha
  have ht := (he.small h.toBasic).weak
  have hf := (he.units h.toBasic).freeze h.toBasic hv.ready C hm hy
    ((ht.bounded _).trans hz) ((ht.bounded _).trans hp) (h.regular _)
  have hg := hs.units.freeze h.toBasic hv.ready C hm hy
    (by rw [one_mul]; exact hz) (by rw [one_mul]; exact hq) (h.regular _)
  exact hf.feasible hg h.toBasic ht (he.area h.toBasic hv.ready C hn (hz.trans hy))

end Spot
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


lemma Resting.active (hn : ¬Resting P d) : ∃ t, (d,t) ∈ P.roles := by
  by_contra he
  exact hn ⟨fun hh => he ⟨true,hh⟩,fun hh => he ⟨false,hh⟩⟩

def Light (f : Family B D F i X univ K) (P : FastSector.Pattern C) (j j' : Fin n) :=
  f.Adjoins j j' ∧ (Resting P (i j) ↔ ¬ Resting P (i j')) ∧
    (f.spot C j 1).mass ≲ₐ f.slotCharge j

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

namespace Zone
variable (Z : h.Zone P l r) (A : f.Scene b α μ R k)
include Z A


lemma rest_at (hj : h.Present l r j) (hs : Resting P (i j))
    (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Passive V (i j) ∧ f.slotCharge j ≲ₐ (f.spot C j ρ).y := by
  have hh := Z.passive A hj hs
  exact ⟨hh.kind_at hρ,((hh.point _ hρ).passive_price (hh.kind_at hρ) (hh.level _ hρ)).1⟩

lemma light_switch (hj : h.Present l r j) (hj' : h.Present l r j')
    (hh : Light f P j j') (ht : f.slotCharge j ≍ₐ f.slotCharge j') :
    (f.spot C j 1).Feasible (C.vector (i j)) (C.vector (i j')) (f.slotCharge j) := by
  obtain ⟨he,hp,hm⟩ := hh
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hb := Z.point _ hj _ h₁
  have hz := hb.toBasic.altitude hm (Record.budget_small A C hj.2 h₁).weak
  have hₗ : (f.spot C j 1).pay (C.vector (i j)) ≲ₐ f.slotCharge j := by
    rw [Record.paid C hj.2 h₁,Dominated.neg_left]
  have hᵣ : (f.spot C j 1).pay (C.vector (i j')) ≲ₐ f.slotCharge j := by
    rw [Record.paid_right C he,Dominated.neg_left]; exact ht.2
  by_cases hs : Resting P (i j)
  · obtain ⟨t,ha⟩ := Resting.active (hp.mp hs)
    obtain ⟨hs',hy⟩ := Z.rest_at A hj hs h₁
    exact (hb.feasible (p := (i j',t)) (i := i j) Z.valid (Window.projected A) ha hs' hm hy hz hᵣ hₗ).swap
  obtain ⟨t,ha⟩ := Resting.active hs
  obtain ⟨hs',hy⟩ := Z.rest_at A hj' (not_not.mp (mt hp.mpr hs)) h₀
  have hy' := (Record.links C he.lt he.gap).y
  change (f.spot C j 1).y = (f.spot C j' 0).y at hy'
  rw [Spot.Passive,← hy'] at hs'
  rw [← hy'] at hy
  have hx := (Record.links C he.lt he.gap).x
  change (f.spot C j 1).x = (f.spot C j' 0).x at hx
  rw [Spot.size,← hx] at hs'
  exact hb.feasible (p := (i j,t)) (i := i j') Z.valid (Window.projected A) ha hs' hm (ht.1.trans hy) hz hₗ hᵣ

end Zone
end Node
end Hierarchy.Family

end STLC3
