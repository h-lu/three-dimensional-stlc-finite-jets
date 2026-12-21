/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Tame.Preparation
namespace Short
variable {δ' γ : ℝ}

variable {P : Model D v} {U : Sample A H}

variable {hz : X.velocity v 0 = 0} {G : Comparison.Row} {J : Space → State}

def duo (i : Label m) (hv : InCube v) (hz : X.velocity v 0 = 0) : Comparison.Duo X where
  u := corner i
  v := v
  first := corner_cube i
  second := hv
  fast := true
  slow := by simp
  zero := hz

def chart (D : Channel F X i) (A : ℝ → ℝ) (t : ℝ) := D.I ∘ place A t

def stretch (b t : ℝ) : Space →L[ℝ] Space :=
  let a := ContinuousLinearMap.fst ℝ ℝ Pair
  let p := ContinuousLinearMap.snd ℝ ℝ Pair
  let z := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p
  let x := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p
  (b • x).prod ((t • a).prod (t • z))

lemma stretch_apply (b t : ℝ) (w : Space) :
    stretch b t w = (b*w.2.2,t*w.1,t*w.2.1) := rfl

lemma place_derivative (A : ℝ → ℝ) (t : ℝ) (w : Space) :
    HasFDerivAt (place A t) (stretch (width A t) t) w := by
  have he : place A t = fun u => stretch (width A t) t u + (0,t,0) := by
    ext u <;> simp [stretch_apply,place,coordinates]
    ring
  rw [he]
  exact (stretch _ _).hasFDerivAt.add_const _

lemma chart_derivative (hh : DifferentiableAt ℝ D.I (place A t w)) :
    DifferentiableAt ℝ (chart D A t) w ∧
    ∀ u : Space, fderiv ℝ (chart D A t) w u = fderiv ℝ D.I (place A t w)
      (width A t*u.2.2,t*u.1,t*u.2.1) := by
  have hd := hh.hasFDerivAt.comp w (place_derivative A t w)
  exact ⟨hd.differentiableAt,fun u => by rw [chart,hd.fderiv]; rfl⟩

open Comparison.Duo

lemma chart_at (hv : InCube v) (hz : X.velocity v 0 = 0) (ht : 0 < t) (hM : 0 < M)
    (hh : InBox D v M δ r (place A t (point G p)))
    (he : Scaled D v A t G (point G p)) (hc : width A t ≤ 8*‖place A t (point G p)‖) :
    ChartAt (duo i hv hz) (chart D A t) G (F.point 0 1) (8*M) (width A t) t δ p := by
  obtain ⟨hd,hu⟩ := chart_derivative hh.regular
  refine ⟨hd,?_,?_,?_,?_,?_⟩
  · rw [hu]
    have h₁ : (width A t*moveCol.2.2,t*moveCol.1,t*moveCol.2.1) =
        width A t • ((1,0,0):Space) := by ext <;> simp [moveCol]
    rw [h₁,map_smul,hh.first]
    rfl
  · rw [hu]
    have h₁ : (width A t*(column G p).2.2,t*(column G p).1,t*(column G p).2.1) =
        (D.longitudinal v (place A t (point G p)),D.pair v (place A t (point G p))) := by
      unfold Scaled at he
      dsimp only [point] at he
      simp only [column,he.1,he.2.1,he.2.2,mul_div_cancel₀ _ ht.ne',
        mul_div_cancel₀ _ (width_pos A ht).ne']
      rfl
    rw [h₁,hh.second]
    rfl
  · rw [hu]
    have h₁ : (width A t*clockCol.2.2,t*clockCol.1,t*clockCol.2.1) =
        t • ((0,1,0):Space) := by ext <;> simp [clockCol]
    rw [h₁,map_smul,norm_smul,Real.norm_of_nonneg ht.le]
    linarith only [mul_le_mul_of_nonneg_left hh.time ht.le,mul_pos hM ht]
  · rw [hu]
    have h₁ : (width A t*heightCol.2.2,t*heightCol.1,t*heightCol.2.1) =
        t • ((0,0,1):Space) := by ext <;> simp [heightCol]
    rw [h₁,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg ht.le,mul_comm δ]
    exact mul_le_mul_of_nonneg_left hh.up ht.le
  exact hc.trans ((mul_le_mul_of_nonneg_left hh.lower (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (mul_assoc _ _ _).symm)

end Short
end Channel
end MonotoneChart
end STLC3
