/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ClearCycles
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


structure Jump (f : Family B D F i X univ K) (P : FastSector.Pattern C) (j j' : Fin n) : Prop where
  lt : j < j'
  left : ¬Resting P (i j)
  right : ¬Resting P (i j')
  gap : Gap f P j j'

lemma touches (hj : f.Live j) (hj' : f.Live j') (he : j < j') :
    ∃ y, y ≤ j' ∧ f.Adjoins j y := by
  classical
  let S := Finset.univ.filter (fun y => j < y ∧ f.Live y)
  have ht : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hj'⟩
  let y := S.min' ⟨j',ht⟩
  have hy : y ∈ S := S.min'_mem _
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hy).2
  exact ⟨y,S.min'_le _ ht,h₁,hj,h₂,fun z hz hz' hl => hz'.not_ge
    (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hl⟩))⟩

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

lemma cross (hj : h.Cell g l r j) (hj' : h.Cell g l r j') (he : Jump f P j j') :
    (f.spot C j 1).Close (f.spot C j' 0) 0 ∧
    (f.Adjoins j j' ∨ h.groupCharge g ≪ₐ (f.spot C j 1).mass) := by
  obtain ⟨y,hy,hu⟩ := touches hj.2 hj'.2 he.lt
  rcases hy.eq_or_lt with rfl|hy
  · exact ⟨(Record.links C hu.lt hu.gap).close 0,.inl hu⟩
  have hp := he.gap y ⟨hu.lt,hy⟩ hu.next
  have hm := W.heavy hj (hj.between hj' ⟨hu.lt.le,hy.le⟩ hu.next) hu
    ⟨fun h => (he.left h).elim,fun h => (h hp).elim⟩
  have hc := W.zone.group_gap A (le_refl _) (Nat.lt_succ_self _)
    (hj.present W.bound) (hj'.present W.bound) he.lt he.gap
  exact ⟨(hc.symm.tight hm.weak).symm,.inr hm⟩

lemma cross_back (hj : h.Cell g l r j) (hj' : h.Cell g l r j') (he : Jump f P j j') :
    (f.spot C j' 0).Close (f.spot C j 1) 0 ∧
    (f.Adjoins j j' ∨ h.groupCharge g ≪ₐ (f.spot C j' 0).mass) := by
  obtain ⟨hh,hs⟩ := W.cross A hj hj' he
  exact ⟨hh.symm,hs.imp_right fun h => h.trans (hh.symm.mass_equiv (no_size _)).lower⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
