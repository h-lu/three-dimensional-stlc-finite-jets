/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreePosition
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
variable (U : h.Free P g l r)
include U

omit U D₀ ha hk in
lemma v_down (J : h.Thread P g l r false j j') (hρ : ρ ∈ Icc (0:ℝ) 1) :
    Under (P.G (f.spot C j' ρ)) (P.G (f.spot C j 0)) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  exact Spot.profile_under (W.point J.start.cell h₀).toBasic (W.point J.stop.cell hρ).toBasic
    (W.v_fixed A J h₀ hρ).symm (W.v_fall A hn J h₀ hρ (fun _ => hρ.1)).1 P

lemma steady_thread (hj : h.Centered P g l r false j) (hj' : h.Centered P g l r false j')
    (J : h.Thread P g l r false j j')
    (hg : P.G (f.spot C j 0) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ M) :
    (f.spot C j 0).Steady (f.spot C j' 1) P M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu {y} (hy : h.Play P g l r false y) (he : y ∈ Icc j j') :=
    J.piece (left_mem_Icc.mpr J.order) he he.1 J.start hy
  have hh {y} (hy : h.Play P g l r false y) (he : y ∈ Icc j j') :=
    (W.v_down A hn (hu hy he) h₀).weak.trans hg
  have hf {y} (hy : h.Play P g l r false y) (he : y ∈ Icc j j') :=
    ((W.v_fixed A (hu hy he) h₀ h₀).lower.mul_left _).trans hr
  refine J.transit (fun S D => S.Steady D P M) ?_ ?_ (fun _ _ _ u v => u.trans v)
  · intro y hy he
    exact W.steady_leg A D₀ ha hk hn U (hj.within hj' hy he) (hh hy he) (hf hy he)
  intro u v _ hv hu' hv' he hg'
  have hc := W.cross A hu'.cell hv'.cell ⟨he,hu'.active,hv'.active,hg'⟩
  exact hc.1.steady P (W.outbound A D₀ ha hk hn (hj.within hj' hv' hv) h₀
    (hh hv' hv) (hf hv' hv)).1 (hh hv' hv)

end Clear
end Node
end Hierarchy.Family

end STLC3
