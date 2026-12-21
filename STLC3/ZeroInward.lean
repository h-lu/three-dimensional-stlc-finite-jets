/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DominantAmount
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


variable {P : Pattern C}

lemma Pattern.Valid.lowest (hv : P.Valid) :
    ∃ d, (d,false) ∈ P.roles ∧ ∀ e, (e,false) ∈ P.roles → V.height d ≤ V.height e := by
  classical
  let s := Finset.univ.filter fun i => (i,false) ∈ P.roles
  have hu : C.carrier ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.carrier⟩
  obtain ⟨d,hd,hm⟩ := Finset.exists_min_image s V.height ⟨_,hu⟩
  exact ⟨_,(Finset.mem_filter.mp hd).2,fun _ he =>
    hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩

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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : C.ε < 0)
include D₀ ha hk hn
variable (hz : P.key = 0) {x z : Fin n}
include hz

theorem zero_inward (hs : l+4 ≤ r) : False := by
  obtain ⟨d,hd,hm⟩ := W.zone.valid.lowest
  obtain ⟨j,hj,rfl,_⟩ := W.pick (t := l+1) hd (by omega) (by omega)
  have hj' := W.center (Play.mk hj hd) (by omega) (by omega) (by omega)
  obtain ⟨x,hx,_⟩ := W.cycle true (t := l+2) (by omega) (by omega)
  obtain ⟨y,hy,_⟩ := W.cycle false (t := l+3) (by omega) (by omega)
  obtain ⟨u,hu,hU,he,hh⟩ := W.zero_single A D₀ ha hk hn hz hj'
    (hx.extend (by omega) (by omega)) (hj.before hx.cell le_rfl)
  obtain ⟨v,z,_,hZ,J,hl,hg⟩ := hU.leave (hy.extend (by omega) (by omega))
    (hu.trans_lt (hx.cell.before hy.cell le_rfl))
  have path := W.bridge A hj'.toPlay hZ J he hl hh hg
  have h₁ := (W.turn_in A hj'.cell hU.cell hj'.mem hU.mem he hh).v_bound (W.charge hU.cell).1
  have h₂ := (W.turn_out A J.stop.cell hZ.cell J.stop.mem hZ.mem hl hg).v_bound (W.charge J.stop.cell).1
  have hr := W.zero_end A ha hn hz hj'.toPlay hU he hh
  have ht := path.drop h₁ h₂ hn hk (f.slot_spread ((he.trans_le J.order).trans hl))
    (FastSector.Pattern.zero_cost hz _ _) hr (FastSector.Pattern.zero_cost hz _ _)
  exact ht.not_ge (hm _ hZ.mem)

omit hn hz in
theorem nonzero (hs : l+4 ≤ r) : P.key ≠ 0 := by
  intro hz
  rcases C.ε_ne.lt_or_gt with he|he
  · exact W.zero_inward A D₀ ha hk he hz hs
  exact W.zero_outward A D₀ ha hk he hz (by omega)

end Clear
end Node
end Hierarchy.Family

end STLC3
