/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotSelection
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

namespace Tested
variable (U : h.Tested V Ξ l r)
include U

lemma report (P' : FastSector.Pattern C')
    (hp : ∀ Q, h.Inside l r Q → P'.Leads (V.rad Q) (V.width Q))
    (hq : h.Inside l r Q) (hb : S.Basic)
    (hx : V.rad Q ≍ₐ S.x) (hy : V.width Q ≍ₐ S.y) (hr : ∀ d ∈ P'.roles, S.Role V' d) :
    S.Report P' := by
  refine ⟨hb,?_,?_,hr⟩
  · exact (hp _ hq).imp (fun ht => ht.congr hx hy) id
  intro d hd
  obtain ⟨a,_,ha⟩ := U.front ((C'.trace_subset d.1).trans U.traces) hq hx hy hd
  exact ⟨a,ha⟩

lemma matched (hP : S.Report P) (hv : P.Valid) (ha : P.Quiet)
    (hd : (d₀.val,true) ∈ P.roles)
    (hh : P'.roles = P.roles)
    (hp : ∀ Q, h.Inside l r Q → P'.Leads (V.rad Q) (V.width Q))
    (hq : h.Inside l r Q) (hx : V.rad Q = S.x) (hy : V.width Q = S.y) :
    S.Matched P d₀ P' := by
  obtain ⟨⟨ht,hu⟩,_,_⟩ := pivot_parts U.pairs P d₀ P'
  have he : V.rad Q ≍ₐ S.x := by rw [hx]
  have hf : V.width Q ≍ₐ S.y := by rw [hy]
  have H₀ : S.Pivot P d₀ :=
    ⟨hP,hv,ha,hd,U.front ht hq he hf,U.front hu hq he hf⟩
  apply H₀.matched hh _ (U.distinct hq hx hy) U.pairs
  apply U.report P' hp hq H₀.plane (he.trans H₀.x_size.symm) (hf.trans H₀.y_size.symm)
  rintro ⟨i,τ⟩ hi
  rw [hh] at hi
  exact H₀.shifted_role hi H₀.x_size H₀.y_size

end Tested
end Node
end Hierarchy.Family

end STLC3
