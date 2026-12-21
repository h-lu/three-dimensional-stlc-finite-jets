/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThreadTransit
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
variable (hp : P.key ≠ 0) {x z : Fin n} {σ : ℝ}

include hp in
lemma v_middle_descent (hj : h.Centered P g l r false j) (hj' : h.Centered P g l r false j')
    (J : h.Thread P g l r false j j') (hlt : j < j')
    (hs : (f.spot C j 0).FullProfile P (h.groupCharge g) M)
    (hd : (f.spot C j' 1).FullProfile P (h.groupCharge g) M) :
    (f.spot C j 1).Descent (f.spot C j' 0) P M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine J.chain (fun u v => (f.spot C u 1).Descent (f.spot C v 0) P M) hlt ?_ ?_
  · intro u v _ hv hu hv' he hh
    have hd' := W.profile_between A hn J hs hd hv' hv h₀
    apply (W.cross A hu.cell hv'.cell ⟨he,hu.active,hv'.active,hh⟩).1.descent
    exact (W.outbound A D₀ ha hk hn (hj.within hj' hv' hv) h₀ hd'.main.1 hd'.minor.weak).1
  intro u y v hu hv hy _ hyy _ h₁' h₂'
  have he : y ∈ Icc j j' := ⟨hu.1.trans hy.1.le,hy.2.le.trans hv.2⟩
  have hs' := W.v_step A D₀ ha hk hn hp (hj.within hj' hyy he)
    (W.profile_between A hn J hs hd hyy he h₀) (W.profile_between A hn J hs hd hyy he h₁)
  exact (h₁'.trans hs'.1).trans h₂'

end Clear
end Node
end Hierarchy.Family

end STLC3
