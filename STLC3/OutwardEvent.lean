/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledSpin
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


def eventSize (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) :=
  C.l₀ (i j) (f.spot C j 1)


structure Event (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) (j : Fin n) :
    Prop extends h.Centered P g l r false j where
  level : P.G (f.spot C j 1) ≍ₐ f.slotCharge j*eventSize f C j
  high : (f.spot C j 1).x ≪ₐ eventSize f C j

def BigAt (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (j : Fin n) (ρ : ℝ) :=
  P.G (f.spot C j ρ) + h.groupCharge g*(f.spot C j ρ).x ≲ₐ
    f.slotCharge j * C.l₀ (i j) (f.spot C j ρ)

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

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn

omit W A D₀ ha hk hn in
lemma _root_.STLC3.Hierarchy.Family.Node.group_positive (h : f.Node a I) (g : Fin B) :
    0 < h.groupCharge g := by
  have he := (f.common_pos (h.group g).r).filter_mono tiny_le
  exact along_pos.mpr he

lemma event (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (he : h.BigAt P g j ρ) : h.Event P g l r j := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hi := W.point hj.cell hρ
  have hd := W.point hj.cell h₁
  have L := W.phase A hj.cell hj.mem
  have hg := P.nn hi.toBasic
  have hr := (mul_pos (h.group_positive g) hi.xp).le
  have hh := W.big_all D₀ hj.toPlay hρ ((last hg hr).trans he)
  have hx := hh _ (hj.cell.present W.bound) _ h₁
  have hu := (W.charge hj.cell).2.mul_faint hx
  have hf := W.end_upper A ha hk hn hj (left_abs _ _) (right_abs _ _)
  have hu' := Dominated.abs_right.mp (hf.absorb (Faint.abs_left.mpr hu))
  refine ⟨hj,⟨?_,hu'⟩,hx⟩
  have hv := (first hg hr).trans he
  rw [FastSector.Pattern.dense ha W.zone.valid,FastSector.Pattern.fee_ratio] at hv
  have hs := P.density_bound hd.toBasic hi.toBasic (L.fix_x h₁ hρ).size
    (below hd.yp.le (L.y_falls hn hρ).1)
  rw [eventSize,FastSector.Pattern.dense ha W.zone.valid,FastSector.Pattern.fee_ratio]
  exact ((hs.trans (hv.cancel hi.yp.ne')).trans
    (FastSector.Pattern.fee_compare C _ _ (L.fix_x h₁ hρ)).lower).mul_right _

end Clear
end Node
end Hierarchy.Family

end STLC3
