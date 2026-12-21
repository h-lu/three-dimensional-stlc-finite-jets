/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowMixture
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

def blend (u v : Input m) (a : Bool) := if a then mix u v else u

structure Ordered (B : Leg S X u) (D : Leg S X v) : Prop where
  speed : B.k ≤ D.k
  residual : B.l ≤ D.l
  opposite : area F S.axis B.r * area F S.axis D.r < 0


namespace Leg
variable (B : Leg S X u) (D : Leg S X v)

def Larger (B : Leg S X u) (D : Leg S X v) :=
  B.l < D.l ∨ B.l = D.l ∧ |area F S.axis D.r| ≤ |area F S.axis B.r|

lemma larger_or : B.Larger D ∨ D.Larger B := by
  rcases lt_trichotomy B.l D.l with h|h|h
  · exact .inl (.inl h)
  · rcases le_total |area F S.axis D.r| |area F S.axis B.r| with hs|hs
    · exact .inl (.inr ⟨h,hs⟩)
    exact .inr (.inr ⟨h.symm,hs⟩)
  exact .inr (.inl h)

lemma lower_residual (hl : B.Larger D) :
    ∃ y : State, Leading B.l (ArcFlow.residual S.Q (X.velocity v) D.a) y ∧
      |area F S.axis y| ≤ |area F S.axis B.r| := by
  rcases hl with hl|⟨hl,hh⟩
  · exact ⟨_,D.lead.mono hl,by simp [MonotoneChart.area,det]⟩
  exact ⟨_,hl.symm ▸ D.lead,hh⟩

theorem choose (hl : B.Larger D) (hs : area F S.axis B.r * area F S.axis D.r < 0) :
    ∃ (a : Bool) (A : Leg S X (blend u v a)), Ordered A D := by
  have hh : B.l ≤ D.l := hl.elim le_of_lt (fun h => h.1.le)
  rcases le_or_gt B.k D.k with hk|hk
  · exact ⟨false,B,hk,hh,hs⟩
  obtain ⟨y,hy,he⟩ := B.lower_residual D hl
  have ht := mix_sign hs he
  rw [← area_mix] at ht
  have ha : Apart F S.axis ((4/5:ℝ) • B.r + (1/5:ℝ) • y) :=
    left_ne_zero_of_mul ht.ne
  have hm : F.P ((4/5:ℝ) • (0:State) + (1/5:ℝ) • D.e) ≠ 0 := by
    rw [smul_zero,zero_add,map_smul]
    exact smul_ne_zero (by norm_num) D.moving
  let A : Leg S X (mix u v) :=
    ⟨mix_cube B.cube D.cube,mix_rest B.rest D.rest,mix_neg B.negative D.negative,
      D.k,_,mix_yield (B.full.mono hk) D.full,hm,
      B.l,fun s => 4/5*B.a s+1/5*D.a s,_,
      (analyticAt_const.fun_mul B.regular).fun_add (analyticAt_const.fun_mul D.regular),
      mix_residual B.lead hy,ha⟩
  exact ⟨true,A,le_rfl,hh,ht⟩

end Leg
end Coupled
end STLC3
