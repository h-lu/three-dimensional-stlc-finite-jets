/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeRadius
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

variable (hw : C.Room K P.spread)
include hp hw

lemma free_torque (J : h.Complete P g l r false x j j' z) : (P.a:ℝ)*P.B (i j) = 0 := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hr := W.free_radius A D₀ ha hk hn hp U hw J
  have he := W.entry_torque A ha hn U J (same _) hr.weak
  have ht := (W.radius_cost J.left _).1.faint hr
  have hu := (W.radius_cost J.right _).1.faint hr
  have hf := he.trans (Slack.le_zero (Faint.unit_mul ((f.spot C j 0).ay_size _) ht))
  have hx := W.v_fixed A J.path h₀ h₁
  have hr' := (hx.lower.mul_left _).faint hr
  have hg' := (W.v_down A hn J.path h₁).weak
  have hh := W.exit_torque A ha hn U J hg' hr'
  have hs := W.steady_thread A D₀ ha hk hn U J.start J.stop J.path (same _) hr.weak
  have hd := hs.carry _ (W.reads A D₀ ha hk hn U J.start h₀ (same _) hr.weak)
  have hd' := W.reads A D₀ ha hk hn U J.stop h₁ hg' hr'.weak
  have hq := ((hd'.weighted (T := (f.spot C j' 1).P C)
    (by rw [sub_self]; exact no_cost _)).reverse.step
    (hd.weighted (by rw [sub_self]; exact no_cost _)))
  rw [add_sub_add_left_eq_sub] at hq
  have hb := W.whole_formula A D₀ ha hk hn U J (same _) hr.weak
  have hl := hb.sub ((Faint.unit_mul P.cy hu).sub (Faint.unit_mul P.cy ht))
  rw [add_sub_add_comm,add_sub_cancel_left] at hl
  have hm := hf.both ((hh.trans (Slack.of_error hq)).trans (Slack.of_error hl))
  rw [sub_zero] at hm
  by_contra hn'
  exact unit_of_ne (P.positive hp (W.point J.start.cell h₀).toBasic).ne'
    ((scalar_factor hn' _).2.faint hm)

end Clear
end Node
end Hierarchy.Family

end STLC3
