/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CurvatureLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PolynomialFlow

lemma lift_deriv (n : ℕ) (v : ℝ) : HasDerivAt (liftHeight n) ((1+v)^n) v := by
  rw [show liftHeight n = _ from funext (lift_formula n)]
  have hh := (((((hasDerivAt_id' v).const_add 1).pow (n+1))).sub_const 1).div_const ((n:ℝ)+1)
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0)] using! hh

lemma lift_curvature {g : ℝ → ℝ} {n m : ℕ} {a b c : ℝ}
    (h : ∀ᶠ r in 𝓝 (0:ℝ), g r = a*liftHeight n r - b*liftHeight m r + r*c) :
    deriv (deriv g) 0 = a*n - b*m := by
  have hh : g =ᶠ[𝓝 0] (fun r => a*liftHeight n r - b*liftHeight m r + r*c) := h
  have he : deriv g =ᶠ[𝓝 0] (fun r => a*(1+r)^n-b*(1+r)^m+c) := by
    apply hh.deriv.trans
    filter_upwards with r
    simpa only [one_mul] using! ((((lift_deriv n r).const_mul a).sub
      ((lift_deriv m r).const_mul b)).add ((hasDerivAt_id' r).mul_const c)).deriv
  rw [he.deriv_eq]
  have hd := (hasDerivAt_id' (0:ℝ)).const_add 1
  simpa using! ((((hd.pow n).const_mul a).sub ((hd.pow m).const_mul b)).add_const c).deriv

end FastSector.PolynomialFlow

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

open FastSector.PolynomialFlow MatchEnd
variable {J : Individual C (i x)} {J' : Individual C (i z)}
    {R₀ : (f.spot C x 1).Extension L J} {R₁ : (f.spot C z 0).Extension L J'}
    {U : (f.spot C z 0).Shifted L R₀.down} {T₀ : f.Target C z L}

namespace MatchEnd.Solution
variable (E : Solution (residual R₀ R₁ U T₀) (heightPart R₀ R₁))
    (A : f.Revision x z L (R₀.opening.state C) (U.state C))

include E A in
lemma inequality (H₀ : f.Scene b α μ R k) (he : x < z) (hx : f.Live x) (hz : f.Live z)
    (hl : f.slotCharge x*C.l₀ (i x) (f.spot C x 1) ≲ₐ grain^L)
    (hr : f.slotCharge z*C.l₀ (i z) (f.spot C z 0) ≲ₐ grain^L) :
    R₁.height*J'.key.2 ≤ R₀.height*J.key.2 := by
  obtain ⟨u,hu,hu',_⟩ := f.price_coefficient x ((R₀.bounded.mul_left _).trans hl)
  obtain ⟨v,hv,hv',_⟩ := f.price_coefficient z ((R₁.bounded.mul_left _).trans hr)
  have hh := SecondOrder.limit_nonnegative (E.objective_an A hu hv)
    (E.objective_min A H₀ he hx hz hu' hv')
  rw [lift_curvature (E.objective_face A u v)] at hh
  exact sub_nonneg.mp hh

end MatchEnd.Solution

end Hierarchy.Family

end STLC3
