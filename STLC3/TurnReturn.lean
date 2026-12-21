/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

open ArcFlow
variable {a : ℝ → ℝ} {v : Input m} {V : Field} {e : ℕ} {u : State}

open Turn
variable {j : Label m} {C : ℝ}

lemma plane_radial (A : RadialArc w.plane) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖w.plane s‖ < 2*‖radial w.plane s‖ := by
  apply A.leading.norm_lt (A.leading.euler A.pos)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hp : 1 ≤ (A.k:ℝ) := by exact_mod_cast A.pos
  have hv := norm_pos_iff.mpr A.ne
  linarith [le_mul_of_one_le_left hv.le hp]

lemma cross_analytic (hv : AnalyticAt ℝ V 0) : AnalyticAt ℝ (w.cross V) 0 :=
  det_analytic (radial_analytic w.plane_analytic)
    ((F.P.analyticAt _).comp (hv.comp_of_eq w.q_analytic w.q_zero))

lemma liftCross_analytic (hv : AnalyticAt ℝ V 0) : AnalyticAt ℝ (w.liftCross V) 0 :=
  det_analytic (radial_analytic w.plane_analytic)
    ((F.P.analyticAt _).comp (hv.comp_of_eq w.raised_analytic w.raised_zero))

lemma cross_error (h : f.Realizes P Q b c) (hv : AnalyticAt ℝ V 0) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), |w.liftCross V s - w.cross V s| ≤
      ‖radial w.plane s‖ * (d * w.price s) := by
  have ht := (w.field_error h hv).const_mul ‖F.P‖
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hd,w.price_pos h] with s hs hp
  rw [← mul_div_assoc,div_le_iff₀ hp] at hs
  rw [liftCross,cross,← det_sub,← map_sub]
  exact (det_le _ _).trans
    (mul_le_mul_of_nonneg_left ((F.P.le_opNorm _).trans hs) (norm_nonneg _))

/-- Quantitative crossing on the original arc with the original covector. -/
def Crossing (V : Field) (C : ℝ) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < w.liftCross V s * w.cross V s ∧
    ‖w.plane s‖ * |w.p s (V (w.q s))| < C * |w.cross V s|

variable {w}
lemma Transverse.mono (ht : w.Transverse V d) (hd : d ≤ C) : w.Transverse V C :=
  Eventually.mono ht fun _ hs => hs.trans_le (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

lemma signed_estimate {x y a : ℝ} (hc : 0 < C) (ha : 0 < a)
    (hx : a < C * |x|) (hd : C * |x-y| ≤ a/2) :
    0 < x * y ∧ a < 2*C*|y| := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h] at hx
    have he := (mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) hc.le).trans hd
    have hy : y < 0 := neg_of_mul_neg_right (by linarith : C*y < 0) hc.le
    rw [abs_of_neg hy]
    exact ⟨mul_pos_of_neg_of_neg (by
      exact neg_of_mul_neg_right (by linarith : C*x < 0) hc.le) hy,by linarith⟩
  rw [abs_of_nonneg h] at hx
  have he := (mul_le_mul_of_nonneg_left (le_abs_self (x-y)) hc.le).trans hd
  have hy : 0 < y := pos_of_mul_pos_right (by linarith : 0 < C*y) hc.le
  rw [abs_of_pos hy]
  exact ⟨mul_pos (pos_of_mul_pos_right (by linarith : 0 < C*x) hc.le) hy,by linarith⟩

theorem Negative.actual (hn : w.Negative V) (A : RadialArc w.plane)
    (h : f.Realizes P Q b c) (hv : AnalyticAt ℝ V 0) (hc : 0 < C)
    (ht : w.Transverse V C) : w.Crossing V (16*C) := by
  obtain ⟨d,hd,hh⟩ := hn.raised h hv
  filter_upwards [ht,hh,w.plane_radial A,w.radial_ne A,w.price_pos h,
    w.cross_error h hv (show 0 < d/(8*C) by positivity)] with s hs hu hp hr hl he
  have hr' := norm_pos_iff.mpr hr
  have he' : C * |w.liftCross V s - w.cross V s| ≤
      ‖radial w.plane s‖ * w.drop V s / 2 := by
    refine (mul_le_mul_of_nonneg_left he hc.le).trans ?_
    field_simp
    linarith only [hu.1,hu.2.1]
  obtain ⟨hx,hy⟩ := signed_estimate hc (mul_pos hr' hu.2.2) hs he'
  refine ⟨hx,?_⟩
  have hq := (mul_pos hd hl).trans_le hu.1
  rw [abs_of_neg (neg_pos.mp hq)]
  linarith only [hy,mul_le_mul_of_nonneg_left hu.2.1 hr'.le,
    mul_lt_mul_of_pos_right hp hq]

end Visit
end Hierarchy.Family
end STLC3
