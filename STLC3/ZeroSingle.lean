/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LaterGrowth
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
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : C.ε < 0)
include D₀ ha hk hn
variable (hz : P.key = 0) {x z : Fin n}
include hz

omit D₀ hk in
lemma zero_end (hj : h.Play P g l r false j) (hx : h.Play P g l r true x)
    (he : j < x) (hh : Gap f P j x) :
    h.groupCharge g*(f.spot C j 1).x ≲ₐ f.slotCharge j*C.l₀ (i j) (f.spot C j 1) :=
  W.exit_lower A ha hn hj hx he hh (FastSector.Pattern.zero_cost hz _ _).weak (same _)

lemma zero_single (hj : h.Centered P g l r false j) (hx : h.Play P g l r true x)
    (he : j < x) : ∃ y, y ≤ x ∧ h.Play P g l r true y ∧ j < y ∧ Gap f P j y := by
  obtain ⟨z,y,hy,hd,J,hzy,hg⟩ := hj.toPlay.leave hx he
  rcases J.order.eq_or_lt with rfl|hjz
  · exact ⟨_,hy,hd,hzy,hg⟩
  have he' := W.zero_end A ha hn hz J.stop hd hzy hg
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := W.big_all D₀ J.stop h₁ he' _ (J.stop.cell.present W.bound) _ h₀
  obtain ⟨u,hu',hh,hl,hg'⟩ := J.stop.prev hj.toPlay hjz
  have hv : h.Play P g l r false u :=
    J.play ⟨hu',hl.le⟩ (hh.elim (fun h => h.cell.2) (fun h => h.cell.2))
      (hh.elim Play.active Play.active)
  obtain ⟨v,hv',hvj⟩ := hj.earlier
  have hw := W.joint A hk hv J.stop hl hg'
    (.inr (W.guard_from A hn J.stop hv' (hvj.trans hjz)))
  have hs := hw.symm.left_bound (FastSector.Pattern.zero_cost hz _ _).weak (same _)
  have hb := (W.charge J.stop.cell).2.mul_faint hu
  have hp := (W.point J.stop.cell h₀).weight W.zone.valid J.stop.mem
  exact (hb.not_ge (mul_pos (f.slotCharge_pos _) hp).ne' hs).elim

end Clear
end Node
end Hierarchy.Family

end STLC3
