/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotRecord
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


variable {d₀ : FastLabel F X} {S : Spot} {V' : View H} {C' : Lens V'}
    {P' : FastSector.Pattern (C.pivot d₀)} {σ : ℝ}

namespace Zone
variable (Z : h.Zone P l r)
include Z

lemma narrow_z (hn : C.ε < 0) (hj : h.Present (l+1) r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).x*(f.spot C j ρ).z ≪ₐ (f.spot C j ρ).y := by
  have ht := hj.extend (Nat.le_succ _) le_rfl
  obtain ⟨g,hg,hg',x,rfl⟩ := hj.group Z.bound
  let p : Fin B := ⟨l,lt_of_lt_of_le Z.order Z.bound⟩
  obtain ⟨y,hy⟩ := h.letter p (Z.members _ Z.valid.ref)
  have hh := Present.index (h := h) y (l := l) (r := r) le_rfl Z.order
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have he := Z.trend hh ht (h.index_lt (g := p) (g' := g) hg y x) h₀ hρ
  have hc := (Z.move.active _ hh).point _ h₀
  have hd := (Z.point _ hh _ h₀).horizontal (i := i (h.index p y)) (hy.symm ▸ Z.valid.ref)
  have hu := ((he.dx hn).weak.mul hc.price).trans
    ((hc.low_fast hd.1 hd.2).1.trans (he.dy hn).weak)
  obtain ⟨w,hw,hh⟩ := Z.move.level _ ht _ hρ
  apply (hh.mul_left _).faint
  rw [mul_add]
  exact ((Z.point _ ht _ hρ).toBasic.small.bounded _).mul_abs.add
    (((hw.mul_left _).trans hu).mul_abs)

end Zone

namespace Tested
variable (U : h.Tested V Ξ l r) (Z : h.Zone P c o)
    (hl : l ≤ c) (hr : o ≤ r) (ha : P.Quiet) (hn : C.ε < 0)
    (hd : (d₀.val,true) ∈ P.roles)
    (hh : P'.roles = P.roles)
    (hp : ∀ Q, h.Inside l r Q → P'.Leads (V.rad Q) (V.width Q))
include U Z hl hr ha hn hd hh hp

lemma mapped (hj : h.Present (c+1) o j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Mapped (f.spot (C.pivot d₀) j ρ) P d₀ P' := by
  have ht := hj.extend (Nat.le_succ _) le_rfl
  have hc := ht.extend hl hr
  exact Record.mapped (U.matched (Z.point _ ht _ hρ) Z.valid ha hd hh hp
    (hc.slice U.stable.bound hρ) (Record.x ..).symm (Record.y f Z.valid.flip ..).symm)
    (Z.narrow_z hn hj hρ)

end Tested
end Node
end Hierarchy.Family

end STLC3
