/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoundaryBalance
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
lemma flat_charge (J : h.Complete P g l r false x j j' z)
    (hs : (f.spot C j 0).FullProfile P (h.groupCharge g) M)
    (hd : (f.spot C j' 1).FullProfile P (h.groupCharge g) M)
    (hy : h.Play P g l r false y) (he : y ∈ Icc j j') :
    f.slotCharge y*C.l₀ (i y) (f.spot C y 0) -
      f.slotCharge y*C.l₀ (i y) (f.spot C y 1) ≪ₐ M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := W.profile_between A hn J.path hs hd hy he h₀
  have hv := W.profile_between A hn J.path hs hd hy he h₁
  have hy' := J.centered hy he
  have hw := W.v_step A D₀ ha hk hn hp hy' hu hv
  have hf := W.begin_balance A D₀ ha hk hn hp J hs
  obtain ⟨hl,hq⟩ := W.finish_balance A D₀ ha hk hn J hd
  have hr : (f.spot C y 1).nonpositive P M ∧ Slack 0 ((f.spot C y 1).balance P) M := by
    rcases he.2.eq_or_lt with rfl|ht
    · exact ⟨hq,hl⟩
    have L := J.path.piece he (right_mem_Icc.mpr J.path.order) ht.le hy J.path.stop
    have hh := W.profile_between A hn J.path hs hd J.path.stop (right_mem_Icc.mpr J.path.order) h₀
    have hb := W.v_middle_descent A D₀ ha hk hn hp hy' J.stop L ht hu hd
    have hk' := (W.v_step A D₀ ha hk hn hp J.stop hh hd).1
    have ht' := hb.trans hk' hq
    exact ⟨ht'.1,hl.trans ht'.2⟩
  apply hw.2 hr.1
  apply Slack.both _ (hw.1 hr.1).2
  apply Slack.trans _ hr.2
  rcases he.1.eq_or_lt with rfl|ht
  · exact hf
  have L := J.path.piece (left_mem_Icc.mpr J.path.order) he ht.le J.path.start hy
  have hh := W.profile_between A hn J.path hs hd J.path.start (left_mem_Icc.mpr J.path.order) h₁
  have hb := W.v_middle_descent A D₀ ha hk hn hp J.start hy' L ht hs hv
  have hk' := (W.v_step A D₀ ha hk hn hp J.start hs hh).1
  exact (hk'.trans hb (hw.1 hr.1).1).2.trans hf

end Clear
end Node
end Hierarchy.Family

end STLC3
