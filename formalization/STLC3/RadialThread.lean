/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CycleThread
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


lemma h_segment (hj : h.Play P g l r true j) :
    (f.spot C j 0).HPath (f.spot C j 1) P (h.groupCharge g) :=
  (W.phase A hj.cell hj.mem).road.reprice (W.charge hj.cell).1

lemma h_gap (hj : h.Play P g l r true j) (hj' : h.Play P g l r true j')
    (he : j < j') (hh : Gap f P j j') :
    (f.spot C j 1).HPath (f.spot C j' 0) P (h.groupCharge g) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc,hs⟩ := W.cross A hj.cell hj'.cell ⟨he,hj.active,hj'.active,hh⟩
  apply Spot.HPath.reprice _ (W.charge hj.cell).1
  apply (W.charged A hj.cell hj.mem h₁).road_gap (W.point hj'.cell h₀) hc
  rcases hs with ha|ha
  · left
    have ht := Record.links C ha.lt ha.gap
    rw [Spot.Q,Spot.Q,Spot.Yp,Spot.Yp,ht.y,ht.py]
  exact .inr ((W.charge hj.cell).1.faint ha)

lemma h_middle (J : h.Thread P g l r true j j') (he : j < j') :
    (f.spot C j 1).HPath (f.spot C j' 0) P (h.groupCharge g) := by
  refine J.chain (fun u v => (f.spot C u 1).HPath (f.spot C v 0) P (h.groupCharge g))
    he (fun _ _ _ _ hj hj' he hh => W.h_gap A hj hj' he hh) ?_
  exact fun _ _ _ _ _ _ _ hy _ h₁ h₂ => (h₁.trans (W.h_segment A hy)).trans h₂

lemma h_whole (J : h.Thread P g l r true j j') :
    (f.spot C j 0).HPath (f.spot C j' 1) P (h.groupCharge g) := by
  rcases J.order.eq_or_lt with rfl|he
  · exact W.h_segment A J.start
  exact ((W.h_segment A J.start).trans (W.h_middle A J he)).trans (W.h_segment A J.stop)

end Clear
end Node
end Hierarchy.Family

end STLC3
