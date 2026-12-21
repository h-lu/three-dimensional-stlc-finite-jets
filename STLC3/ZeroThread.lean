/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroTravel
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
variable (hz : P.key = 0)
include hz

lemma zero_gap (hj : h.Centered P g l r false j) (hj' : h.Centered P g l r false j')
    (he : j < j') (hh : Gap f P j j') :
    (f.spot C j 1).FlatMove (f.spot C j' 0) C (h.groupCharge g) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hd := (W.cross A hj.cell hj'.cell ⟨he,hj.active,hj'.active,hh⟩).1
  exact ⟨hd.radial,(hd.signed C (no_size _) (W.zero_mass A D₀ ha hk hn hz hj' h₀)).1⟩

lemma zero_thread (hj : h.Centered P g l r false j) (hj' : h.Centered P g l r false j')
    (J : h.Thread P g l r false j j') :
    (f.spot C j 0).FlatMove (f.spot C j' 1) C (h.groupCharge g) := by
  rcases J.order.eq_or_lt with rfl|he
  · exact W.zero_leg A D₀ ha hk hn hz hj
  apply (W.zero_leg A D₀ ha hk hn hz hj).trans
  refine Spot.FlatMove.trans ?_ (W.zero_leg A D₀ ha hk hn hz hj')
  refine J.chain (fun u v => (f.spot C u 1).FlatMove (f.spot C v 0) C (h.groupCharge g))
    he (fun u v hu hv hx hy he hh => W.zero_gap A D₀ ha hk hn hz
      (hj.within hj' hx hu) (hj.within hj' hy hv) he hh) ?_
  intro x y z hx hz' hy _ hp _ hu hv
  have hy' := hj.within hj' hp ⟨hx.1.trans hy.1.le,hy.2.le.trans hz'.2⟩
  exact (hu.trans (W.zero_leg A D₀ ha hk hn hz hy')).trans hv

end Clear
end Node
end Hierarchy.Family

end STLC3
