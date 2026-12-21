/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeInterval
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

lemma steady_starts (hj : h.Centered P g l r false j) (hj' : h.Centered P g l r false j')
    (J : h.Thread P g l r false j j')
    (hg : P.G (f.spot C j 0) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ M) :
    (f.spot C j 0).Steady (f.spot C j' 0) P M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu {y} (hy : h.Play P g l r false y) (he : y ∈ Icc j j') :=
    J.piece (left_mem_Icc.mpr J.order) he he.1 J.start hy
  have hh {y} (hy : h.Play P g l r false y) (he : y ∈ Icc j j') :=
    (W.v_down A hn (hu hy he) h₀).weak.trans hg
  have hf {y} (hy : h.Play P g l r false y) (he : y ∈ Icc j j') :=
    ((W.v_fixed A (hu hy he) h₀ h₀).lower.mul_left _).trans hr
  rcases J.order.eq_or_lt with rfl|hlt
  · exact ⟨by rw [sub_self]; exact no_cost _,fun _ h => h⟩
  refine J.chain (fun u v => (f.spot C u 0).Steady (f.spot C v 0) P M) hlt ?_
    (fun _ _ _ _ _ _ _ _ _ k l => k.trans l)
  intro u v hU hV hu' hv' he hg'
  have hc := W.cross A hu'.cell hv'.cell ⟨he,hu'.active,hv'.active,hg'⟩
  apply (W.steady_leg A D₀ ha hk hn U (hj.within hj' hu' hU) (hh hu' hU) (hf hu' hU)).trans
  exact hc.1.steady P (W.outbound A D₀ ha hk hn (hj.within hj' hv' hV) h₀
    (hh hv' hV) (hf hv' hV)).1 (hh hv' hV)

include hp in
lemma same_starts (hj : h.Centered P g l r false j) (hj' : h.Centered P g l r false j')
    (J : h.Thread P g l r false j j')
    (hr : h.groupCharge g*(f.spot C j' 0).x ≲ₐ P.G (f.spot C j' 0)) :
    P.B (i j) = P.B (i j') := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  rcases J.order.eq_or_lt with rfl|hlt
  · rfl
  refine J.chain (fun u v => P.B (i u) = P.B (i v)) hlt ?_
    (fun _ _ _ _ _ _ _ _ _ hu hv => hu.trans hv)
  intro u v hU hV hu hv he hh
  have hv' := J.piece hV (right_mem_Icc.mpr J.order) hV.2 hv J.stop
  have hr' := ((W.v_fixed A hv' h₀ h₀).upper.mul_left _).trans
    (hr.trans (W.v_down A hn hv' h₀).weak)
  have hc := (W.cross A hu.cell hv.cell ⟨he,hu.active,hv.active,hh⟩).1
  have hx := (hc.radial.upper.mul_left _).trans hr'
  have hm := W.outbound A D₀ ha hk hn (hj.within hj' hv hV) h₀ (same _) hr'
  have hf := hc.steady P hm.1 (same _)
  have hu' := W.reads A D₀ ha hk hn U (hj.within hj' hu hU) h₁ (hc.profile P).upper hx
  have hd := W.reads A D₀ ha hk hn U (hj.within hj' hv hV) h₀ (same _) hr'
  exact (hf.carry _ hu').unique hd (same _) hp (W.point hv.cell h₀).toBasic

end Clear
end Node
end Hierarchy.Family

end STLC3
