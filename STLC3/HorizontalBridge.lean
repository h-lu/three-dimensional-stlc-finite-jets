/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroOutward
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

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}


lemma HPath.turnback (J : S.HPath D P T) (hc : S.Close D 0) :
    D.HPath S P T :=
  ⟨J.last,J.first,fun _ => .of_equiv J.last.xp.le hc.radial.symm,
    fun _ => .of_equiv J.first.xp.le hc.radial,hc.lateral.symm,
    fun _ hd hs hq => J.carry hs hd hq⟩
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

variable {c e o w₀ : ℕ} {τ : Bool}

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {x z : Fin n}

lemma leave_path (hj : h.Play P g l r false j) (hx : h.Play P g l r true x)
    (he : j < x) (hh : Gap f P j x) :
    (f.spot C j 1).HPath (f.spot C x 0) P (h.groupCharge g) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc,hs⟩ := W.cross_back A hj.cell hx.cell ⟨he,hj.active,hx.active,hh⟩
  refine Spot.HPath.turnback (Spot.HPath.reprice ?_ (W.charge hx.cell).1) hc
  apply (W.charged A hx.cell hx.mem h₀).road_gap (W.point hj.cell h₁) hc
  rcases hs with ha|ha
  · left
    have ht := Record.links C ha.lt ha.gap
    rw [Spot.Q,Spot.Q,Spot.Yp,Spot.Yp,ht.y,ht.py]
  exact .inr ((W.charge hx.cell).1.faint ha)

lemma enter_path (hy : h.Play P g l r true y) (hz : h.Play P g l r false z)
    (he : y < z) (hh : Gap f P y z) :
    (f.spot C y 1).HPath (f.spot C z 0) P (h.groupCharge g) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨hc,hs⟩ := W.cross A hy.cell hz.cell ⟨he,hy.active,hz.active,hh⟩
  apply Spot.HPath.reprice _ (W.charge hy.cell).1
  apply (W.charged A hy.cell hy.mem h₁).road_gap (W.point hz.cell h₀) hc
  rcases hs with ha|ha
  · left
    have ht := Record.links C ha.lt ha.gap
    rw [Spot.Q,Spot.Q,Spot.Yp,Spot.Yp,ht.y,ht.py]
  exact .inr ((W.charge hy.cell).1.faint ha)

lemma bridge (hj : h.Play P g l r false j) (hz : h.Play P g l r false z)
    (J : h.Thread P g l r true x y) (hl : j < x) (hr : y < z)
    (hg : Gap f P j x) (hh : Gap f P y z) :
    (f.spot C j 1).HPath (f.spot C z 0) P (h.groupCharge g) :=
  ((W.leave_path A hj J.start hl hg).trans (W.h_whole A J)).trans
    (W.enter_path A J.stop hz hr hh)
end Clear
end Node
end Hierarchy.Family

end STLC3
