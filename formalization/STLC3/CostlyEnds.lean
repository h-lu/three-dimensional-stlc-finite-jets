/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandContradiction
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


variable {σ : ℝ} {Δ : Finset ℝ}


def Costly (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) :=
  ∀ j, h.Cell g l r j → P.G (f.spot C j 1) ≲ₐ h.groupCharge g*(f.spot C j 1).x →
    ¬ f.bill j ≲ₐ h.groupCharge g*(f.spot C j 1).x

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : C.ε < 0)
include D₀ ha hk hn
variable (hp : P.key ≠ 0) {x z : Fin n}
include hp

theorem costly (hs : l+4 ≤ r) : h.Costly P g (l+4) r := by
  intro j hj hg hb
  have hc := W.shrink le_rfl hs
  have hu := W.band_before hn hj (by omega) hb hg
  exact hc.band_impossible A D₀ ha hk hn hu hp le_rfl

end Clear

lemma Costly.shrink (W : h.Costly P g l r) (hl : l ≤ c) (hr : e ≤ r) :
    h.Costly P g c e := fun _ hj => W _ (hj.extend hl hr)

end Node
end Hierarchy.Family

end STLC3
