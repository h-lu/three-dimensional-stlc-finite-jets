/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SecondOrder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p v : E}
    {F : Frame} {Φ : E → State} {L : Plane →L[ℝ] ℝ}

def Frame.horizontalDeriv (F : Frame) (Φ : E → State) (p : E) :=
  F.P.comp (fderiv ℝ Φ p)

def Frame.H (F : Frame) (L : Plane →L[ℝ] ℝ) (Φ : E → State) (p : E) :=
  hessian (fun y => F.normal L (Φ y)) p

lemma Frame.H_symm (F : Frame) (L : Plane →L[ℝ] ℝ) (hf : AnalyticAt ℝ Φ p) (v w : E) :
    F.H L Φ p v w = F.H L Φ p w v := by
  have h := ((F.normal L).analyticAt _).comp hf
  exact ((h.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq v w

namespace PriceData.Minimizes
variable {m : ℕ} {X : System m} {D : PriceData X}
    {b : ℝ≥0} {l : ℝ} {x : Plane} {o : Offer}

/-- Equation (12.1) and the extended kernel condition. Only the offered
cost has to be affine on the tested line. The initial state may vary
analytically as part of Φ. -/
theorem kernel (ho : D.Minimizes F b l x o) (hD : HasFDerivAt (D.value F b l) L x)
    (hf : AnalyticAt ℝ Φ p) (he : Φ p = o.1.1)
    (hk : F.horizontalDeriv Φ p v = 0) {c : ℝ}
    (hvalid : ∀ᶠ t in 𝓝 (0:ℝ), ∃ r ∈ D.candidates,
      r.1.1 = Φ (p + t • v) ∧ r.2.1 = o.2.1 + t*c) :
    0 ≤ F.H L Φ p v v := by
  let h := x - F.P o.1.1
  let q := fun t : ℝ => Φ (p + t • v)
  let y := fun t => F.P (q t) + h
  let g := fun t => F.Z (q t) + b*‖h‖ + l*(o.2.1+t*c)
  have hq : AnalyticAt ℝ q 0 := along_analytic hf v
  have hy : AnalyticAt ℝ y 0 := ((F.P.analyticAt _).comp hq).fun_add analyticAt_const
  have hy₀ : y 0 = x := by simp [y,q,he,h]
  have hg : AnalyticAt ℝ g 0 :=
    (((F.Z.analyticAt _).comp hq).fun_add analyticAt_const).fun_add
      (analyticAt_const.fun_mul (analyticAt_const.fun_add
        (analyticAt_id.fun_mul analyticAt_const)))
  have hd : HasDerivAt y 0 0 := by
    have h₁ := (F.P.hasFDerivAt.comp_hasDerivAt 0 (along_deriv hf v)).add_const h
    change F.P (fderiv ℝ Φ p v) = 0 at hk
    rw [hk] at h₁
    exact h₁
  have hm : IsLocalMin (fun t => g t - D.value F b l (y t)) 0 := by
    have hz : g 0 - D.value F b l (y 0) = 0 := by
      simpa only [g,y,q,zero_smul,add_zero,he,zero_mul,h,PriceData.moving] using ho.moving_zero
    filter_upwards [hvalid] with t ht
    obtain ⟨r,hr,hr₁,hr₂⟩ := ht
    rw [hz]
    simpa only [g,y,q,← hr₁,← hr₂,PriceData.moving] using PriceData.moving_nonneg h hr
  have ha := lower hy hg hd (show HasFDerivAt (D.value F b l) L (y 0) by rwa [hy₀]) hm
  have hh : (fun t => g t - L (y t)) =
      fun t => F.normal L (Φ (p + t • v)) + (b*‖h‖ + l*o.2.1 - L h + t*(l*c)) := by
    funext t
    simp only [g,y,q,map_add,Frame.normal,sub_apply,
      ContinuousLinearMap.comp_apply]
    ring
  rw [hh,along_affine (f := fun y => F.normal L (Φ y)) (((F.normal L).analyticAt _).comp hf)] at ha
  exact ha

end PriceData.Minimizes
end STLC3
