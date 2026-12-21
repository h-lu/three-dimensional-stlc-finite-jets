/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardFloor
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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

lemma Clear.consecutive (W : h.Clear P g l r) (hs : l+4 ≤ r) :
    ∃ y u x j j' z, h.Complete P g l r false y u x j ∧ h.Complete P g l r true x j j' z := by
  obtain ⟨a,ha,_⟩ := W.cycle true le_rfl (by omega)
  obtain ⟨b,hb,_⟩ := W.cycle false (t := l+1) (by omega) (by omega)
  obtain ⟨c,hc,_⟩ := W.cycle true (t := l+2) (by omega) (by omega)
  obtain ⟨d,hd,_⟩ := W.cycle false (t := l+3) (by omega) (by omega)
  obtain ⟨y,u,x,j,J,_,_,hj⟩ := (hb.extend (c := l) (e := r) (by omega) (by omega)).enclose
    (ha.extend le_rfl (by omega)) (hc.extend (by omega) (by omega))
    (ha.cell.before hb.cell le_rfl) (hb.cell.before hc.cell le_rfl)
  have hm : h.Play P g l r true j := J.right
  obtain ⟨j',z,_,hz,K₀,he,hh⟩ := hm.leave (hd.extend (by omega) (by omega))
    (hj.trans_lt (hc.cell.before hd.cell le_rfl))
  exact ⟨y,u,x,j,j',z,J,J.path.stop,hz,K₀,J.after,he,J.last,hh⟩

lemma Comparison.strict_sign (W : h.Comparison P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
    (hk : P.Spread K L) (hu : P.Uniform) : (P.a:ℝ)*P.B (i x) < 0 := by
  have hv := W.zone.valid
  have ha : P.a ≠ 0 := fun h =>
    hu.nonzero hv W.nonzero W.quiet hv.carrier
      (P.B_carrier hv.ready ((W.initial A).lateral hv.carrier).1 h)
  exact lt_of_le_of_ne (W.sign A hk)
    (mul_ne_zero (Int.cast_ne_zero.mpr ha) (hu.nonzero hv W.nonzero W.quiet W.left.mem))

theorem Comparison.uniform_impossible (W : h.Comparison P g l r L Δ x j j' z)
    (A : f.Scene b α μ R k) (hk : P.Spread K L) (hu : P.Uniform)
    (J : h.Complete P g l r false y j₀ x j) : False := by
  have ha := W.strict_sign A hk hu
  have hd := W.terminal_floor A hu J ha
  have he := W.domination A hk ha.ne hd
  exact hu.nonzero W.zone.valid W.nonzero W.quiet W.right.mem he.2.2.2.1

theorem Sorting.impossible (W : h.Sorting P g l r L Δ) (A : f.Scene b α μ R k)
    (U : h.Aligned P g l r) (hk : H.Ample L K) (hs : l + riseSpace m 4 ≤ r) : False := by
  obtain ⟨c,hl,hr,hd⟩ := W.no_rise A U hk hs
  have T := W.shrink hl hr
  have hu := T.uniform A hd le_rfl
  obtain ⟨y,u,x,j,j',z,J,J'⟩ := T.consecutive le_rfl
  obtain ⟨d,P',_,G,Z⟩ := (U.shrink hl hr).passage T.toClear W.neg J'
  have hQ := (G.sample T.toClear J'.left.cell).uniform hu W.nonzero
  have hW := T.compare G Z (hk.wide _ _ P').2.1
  exact hW.uniform_impossible A (hk.spread _ _ P') hQ (G.complete J)

end Node
end Hierarchy.Family

end STLC3
