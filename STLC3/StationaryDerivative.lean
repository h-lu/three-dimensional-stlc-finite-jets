/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {l u h a b c w x y z t s k M L : ℝ} {f g : ℝ → ℝ}

abbrev Pair := ℝ × ℝ

def vertical (F : Pair → ℝ) (p : Pair) := fderiv ℝ F p (1,0)

def slope (F G : Pair → ℝ) (k : ℝ) (p : Pair) := (G p + k)/F p

lemma normal_slope {F G : Pair → ℝ} {p : Pair}
    (hf : DifferentiableAt ℝ F p) (hg : DifferentiableAt ℝ G p) (hn : F p ≠ 0) :
    F p * vertical (slope F G k) p = vertical G p - slope F G k p * vertical F p := by
  have hk : DifferentiableAt ℝ (slope F G k) p := by
    simpa only [slope,div_eq_mul_inv] using! (hg.add_const k).mul (hf.inv hn)
  have he : (fun y => G y+k) =ᶠ[𝓝 p] fun y => F y * slope F G k y := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with y hy
    rw [slope,mul_div_cancel₀ _ hy]
  have hd := (hf.hasFDerivAt.mul hk.hasFDerivAt).congr_of_eventuallyEq he
  have hh := DFunLike.congr_fun (hd.unique (hg.hasFDerivAt.add_const k)) ((1,0):Pair)
  simp only [smul_apply,add_apply,smul_eq_mul] at hh
  unfold vertical
  linarith

lemma horizontal_zero {K : Pair → ℝ} {p : Pair} (hk : DifferentiableAt ℝ K p)
    (hs : deriv (fun t => K (p.1,t)) p.2 = 0) :
    fderiv ℝ K p (0,1) = 0 := by
  have hd : HasDerivAt (fun t => (p.1,t)) ((0,1):Pair) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact (hk.hasFDerivAt.comp_hasDerivAt (f := fun t => (p.1,t)) p.2 hd).deriv.symm.trans hs

lemma along_stationary {K : Pair → ℝ} {p : ℝ → Pair} {y : ℝ}
    (hk : DifferentiableAt ℝ K (p t))
    (hs : deriv (fun r => K ((p t).1,r)) (p t).2 = 0)
    (hp : HasDerivAt p (h,y) t) :
    HasDerivAt (fun r => K (p r)) (h*vertical K (p t)) t := by
  have h₁ := horizontal_zero hk hs
  have he : fderiv ℝ K (p t) (h,y) = h*vertical K (p t) := by
    rw [show ((h,y):Pair) = h • ((1,0):Pair) + y • ((0,1):Pair) by
      ext <;> simp,map_add,map_smul,map_smul,h₁,smul_zero,add_zero,smul_eq_mul]
    rfl
  exact he ▸ hk.hasFDerivAt.comp_hasDerivAt t hp

theorem stationary_identity {F G : Pair → ℝ} {p : ℝ → Pair}
    (hf : DifferentiableAt ℝ F (p t)) (hg : DifferentiableAt ℝ G (p t)) (hn : F (p t) ≠ 0)
    (hs : deriv (fun r => slope F G k ((p t).1,r)) (p t).2 = 0)
    (hp : DifferentiableAt ℝ p t) (hd : deriv (fun u => (p u).1) t = h) :
    F (p t) * deriv (fun u => slope F G k (p u)) t =
      h*(vertical G (p t) - slope F G k (p t) * vertical F (p t)) := by
  have hk : DifferentiableAt ℝ (slope F G k) (p t) :=
    by simpa only [slope,div_eq_mul_inv] using! (hg.add_const k).mul (hf.inv hn)
  have hz : HasDerivAt p (h, (deriv p t).2) t := by
    have hh : (deriv p t).1 = h :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hp.hasDerivAt).deriv.symm.trans hd
    rw [← hh]
    exact hp.hasDerivAt
  rw [(along_stationary hk hs hz).deriv,← normal_slope hf hg hn,mul_left_comm]

end Comparison
end STLC3
