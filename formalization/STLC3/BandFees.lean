/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceBand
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
variable (U : h.PriceBand P g l r) {x z : Fin n} {σ : ℝ}
include U

omit ha D₀ in
lemma band_upper (hj : h.Centered P g l r false j)
    (hz : h.Play P g l r false z) (hjz : j < z) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ h.groupCharge g*(f.spot C j 1).x := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := U.main _ hj.cell _ h₁
  obtain ⟨x,hx,hh,he,hg⟩ := hj.toPlay.next hz hjz
  rcases hh with hx'|hx'
  · exact (W.joinL A hk hj hx' he hg hu (same _)).1
  have hxx : x < z := hx.lt_of_ne fun h => (W.point hx'.cell h₀).distinct hx'.mem
    (show (i x,false) ∈ P.roles by rw [h]; exact hz.mem) rfl
  obtain ⟨v,y,_,hy,J,hvy,hg'⟩ := hx'.leave hz hxx
  have L := W.bridge A hj.toPlay hy J he hvy hg hg'
  have hh := W.turn_in A hj.cell hx'.cell hj.mem hx'.mem he hg
  have hd := W.turn_out A J.stop.cell hy.cell J.stop.mem hy.mem hvy hg'
  by_contra hn'
  have hf := smaller hn'
  have hs := (U.main _ hy.cell _ h₀).trans ((L.falling hn).weak.mul_left _)
  exact L.unequal (hh.v_bound (W.charge hx'.cell).1) (hd.v_bound (W.charge J.stop.cell).1)
    hn hk (f.slot_spread ((he.trans_le J.order).trans hvy)) (A.slot_order _) (A.slot_order _)
    ((W.charge hj.cell).trans (W.charge hy.cell).symm) (U.size _ _ hj.cell hy.cell _ h₁ _ h₀)
    (hu.faint hf) hf.weak (hs.faint hf)

omit ha in
lemma band_small (hs : l+4 ≤ r) (hj : h.Play P g l r false j)
    (hρ : ρ ∈ Icc (0:ℝ) 1) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≪ₐ h.groupCharge g*(f.spot C j ρ).x := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨x,hx,hi,_⟩ := W.pick (t := l+1) hj.mem (by omega) (by omega)
  have hx' := W.center (Play.mk hx (show (i x,false) ∈ P.roles by rw [hi]; exact hj.mem))
    (by omega) (by omega) (by omega)
  obtain ⟨z,hz,_⟩ := W.cycle false (t := l+2) (by omega) (by omega)
  have ht := W.band_upper A hk hn U hx' (hz.extend (by omega) (by omega))
    (hx.before hz.cell le_rfl)
  have hm := W.small_all D₀ hx'.toPlay h₁ ht _ (hj.cell.present W.bound) ρ hρ
  rw [hi] at hm
  exact (W.charge hj.cell).1.mul_faint hm

end Clear
end Node
end Hierarchy.Family

end STLC3
