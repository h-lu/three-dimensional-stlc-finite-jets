/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowVisible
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

/-- The only extra direction used for an ordered pair. -/
def mix (u v : Input m) := (4/5:ℝ) • u + (1/5:ℝ) • v

lemma mix_cube (hu : InCube u) (hv : InCube v) : InCube (mix u v) :=
  System.interpolate hu hv (by norm_num) (by norm_num) (by norm_num)

lemma mix_vel (X : System m) (u v : Input m) (x : State) :
    X.velocity (mix u v) x =
      (4/5:ℝ) • X.velocity u x + (1/5:ℝ) • X.velocity v x :=
  System.interpolate_velocity X _ _ (by norm_num) _

lemma mix_rest (hu : X.velocity u 0 = 0) (hv : X.velocity v 0 = 0) :
    X.velocity (mix u v) 0 = 0 := by simp [mix_vel,hu,hv]

lemma mix_neg (hu : S.Negative (X.velocity u)) (hv : S.Negative (X.velocity v)) :
    S.Negative (X.velocity (mix u v)) := by
  obtain ⟨a,ha,h₁⟩ := hu
  obtain ⟨b,hb,h₂⟩ := hv
  refine ⟨4/5*a+1/5*b,by positivity,?_⟩
  filter_upwards [h₁,h₂] with s h₁ h₂
  unfold Ground.drop at *
  rw [mix_vel,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith

lemma coeff_lead (h : Leading k Q q) (a : ℝ) :
    Leading k (fun s => a • Q s) (a • q) := by
  obtain ⟨g,hg,rfl,he⟩ := h
  refine ⟨_,(analyticAt_const (v := a)).fun_smul hg,rfl,?_⟩
  filter_upwards [he] with s hs
  rw [hs,smul_comm]

lemma mix_yield (h : Leading k (fun s => X.velocity u (S.Q s)) x)
    (g : Leading k (fun s => X.velocity v (S.Q s)) y) :
    Leading k (fun s => X.velocity (mix u v) (S.Q s)) ((4/5:ℝ) • x + (1/5:ℝ) • y) :=
  ((coeff_lead h _).add (coeff_lead g _)).congr
    (Eventually.of_forall fun s => (mix_vel X u v (S.Q s)).symm)

lemma mix_residual (h : Leading l (ArcFlow.residual S.Q (X.velocity u) f) x)
    (g : Leading l (ArcFlow.residual S.Q (X.velocity v) p) y) :
    Leading l (ArcFlow.residual S.Q (X.velocity (mix u v)) (fun s => 4/5*f s+1/5*p s))
      ((4/5:ℝ) • x + (1/5:ℝ) • y) := by
  apply ((coeff_lead h _).add (coeff_lead g _)).congr
  apply Eventually.of_forall
  intro s
  unfold ArcFlow.residual
  rw [mix_vel]
  module

lemma area_mix (F : Frame) (q x y : State) :
    area F q ((4/5:ℝ) • x + (1/5:ℝ) • y) =
    4/5*area F q x + 1/5*area F q y := by
  simp [MonotoneChart.area,det]
  ring

lemma mix_sign (hc : a*b < 0) (hd : |c| ≤ |a|) : (4/5*a+1/5*c)*b < 0 := by
  have hu := mul_neg_iff.mp hc
  rcases hu with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [abs_of_pos ha] at hd
    exact mul_neg_of_pos_of_neg (by linarith [(abs_le.mp hd).1]) hb
  rw [abs_of_neg ha] at hd
  exact mul_neg_of_neg_of_pos (by linarith [(abs_le.mp hd).2]) hb

end Coupled
end STLC3
