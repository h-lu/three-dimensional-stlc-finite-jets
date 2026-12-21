/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnShift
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

omit A in
lemma radius_cost (hj : h.Play P g l r true j) (S : Spot) :
    f.slotCharge j*C.d₀ (i j) S ≍ₐ h.groupCharge g*S.x :=
  (W.charge hj.cell).mul (W.zone.valid.d_size hj.mem _)

lemma exit_estimate (ha : P.Quiet) (hj : h.Play P g l r false j)
    (hj' : h.Play P g l r true j') (he : j < j') (hh : Gap f P j j')
    (hg : P.G (f.spot C j 1) ≲ₐ M)
    (ht : h.groupCharge g*(f.spot C j 1).x ≲ₐ M)
    (hm : f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ M) :
    f.bill j ≲ₐ M ∧
      Slack ((f.spot C j 1).contest C (i j') (i j) (f.slotCharge j') (f.slotCharge j))
      (-(C.sign*(f.spot C j 1).drive P (i j) (f.slotCharge j))) M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have w := W.turn_in A hj.cell hj'.cell hj.mem hj'.mem he hh
  have hp := (W.phase A hj'.cell hj'.mem).radial_price h₀
  have ht' := ((w.horizontal.valid.d_size hj'.mem _).1.trans w.close.radial.lower).mul_left
    (f.slotCharge j')
  have hu := ht'.trans (hp.trans w.close.lateral.upper)
  have hl := (W.phase A hj.cell hj.mem).lateral_price h₁
  obtain ⟨N,hn,hr,hl,hb,hy⟩ := common_three hg ((W.radius_cost hj' _).1.trans ht)
    hm w.lateral.height_bound hu hl
  obtain ⟨hc,hs⟩ := W.contest_in A hj hj' he hh (ha _ hj'.mem) hn hr hl hy
  exact ⟨hc.trans hb,hs.scale hb⟩

lemma entry_estimate (ha : P.Quiet) (hj : h.Play P g l r true j)
    (hj' : h.Play P g l r false j') (he : j < j') (hh : Gap f P j j')
    (hg : P.G (f.spot C j' 0) ≲ₐ M)
    (ht : h.groupCharge g*(f.spot C j' 0).x ≲ₐ M)
    (hm : f.slotCharge j'*C.l₀ (i j') (f.spot C j' 0) ≲ₐ M) :
    f.bill j ≲ₐ M ∧
      Slack ((f.spot C j' 0).contest C (i j) (i j') (f.slotCharge j) (f.slotCharge j'))
      (C.sign*(f.spot C j' 0).drive P (i j') (f.slotCharge j')) M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have w := W.turn_out A hj.cell hj'.cell hj.mem hj'.mem he hh
  have hp := (W.phase A hj.cell hj.mem).radial_price h₁
  have hu := ((w.horizontal.valid.d_size hj.mem _).1.mul_left _).trans hp
  have hl := (W.phase A hj'.cell hj'.mem).lateral_price h₀
  have hl' := (w.close.coord C (i j',false)).upper.mul_left (f.slotCharge j')
  have ht' := (W.radius_cost hj (f.spot C j' 0)).1.trans ht
  obtain ⟨N,hn,hr,hl,hb,hy⟩ := common_three ((w.close.profile P).upper.trans hg)
    (((w.close.coord C (i j,true)).upper.mul_left _).trans ht') (hl'.trans hm)
      w.horizontal.height_bound hu (hl'.trans (hl.trans w.close.lateral.lower))
  obtain ⟨hc,hs⟩ := W.contest_out A hj hj' he hh (ha _ hj.mem) hn hr hl hy
  exact ⟨hc.trans hb,(hs.scale hb).adjust (w.close.contest ht' hm)
    ((w.close.drive hg hm).scaled_sub (scalar_size _ C.ε))⟩
end Clear
end Node
end Hierarchy.Family

end STLC3
