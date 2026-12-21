/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}
open PlaneWeight
namespace Model
variable (A : C.Model w t L i) {v : Space}
open Transport.Sheet

lemma flat_formula (hd : 0 < V.δ w i) (hc : A.c = 0) (hv : Ground t v) (hx : 0 < v.1) :
    A.limit v = (A.U,v.1^(w.ratio w.y-w.ratio (V.δ w i)) * A.F₀,0) := by
  rw [A.formula hd hv hx,hc,Polynomial.eval_zero,mul_zero]
  by_cases hu : A.U = 0
  · simp [hu]
  simp [(A.axial hd hu).1,w.ratio_x]

lemma limit_rate (hv : Ground t v) (q : Space) :
    HasDerivAt (fun s : ℝ => A.limit (v + s • q)) (fderiv ℝ A.limit v q) 0 := by
  have he : HasDerivAt (fun s : ℝ => v + s • q) q 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const q).const_add v)
  have hh : HasFDerivAt A.limit (fderiv ℝ A.limit v) (v + (0:ℝ) • q) := by
    simpa using (A.limit_an hv).differentiableAt.hasFDerivAt
  exact hh.comp_hasDerivAt 0 he

lemma flat_y (hd : 0 < V.δ w i) (hc : A.c = 0) (hv : Ground t v) (hx : 0 < v.1) :
    fderiv ℝ A.limit v (0,1,0) = 0 := by
  apply (A.limit_rate hv (0,1,0)).unique
  apply (hasDerivAt_const (0:ℝ) (A.limit v)).congr_of_eventuallyEq
  filter_upwards with s
  have hv' : Ground t (v + s • ((0,1,0) : Space)) := by simpa [Ground] using hv
  rw [A.flat_formula hd hc hv' (by simpa),A.flat_formula hd hc hv hx]
  simp

lemma flat_x (hd : 0 < V.δ w i) (hc : A.c = 0) (hv : Ground t v) (hx : 0 < v.1) :
    (fderiv ℝ A.limit v (1,0,0)).1 = 0 ∧ (fderiv ℝ A.limit v (1,0,0)).2.2 = 0 := by
  have hp : ∀ᶠ s : ℝ in 𝓝 0, 0 < (v + s • ((1,0,0) : Space)).1 := by
    simpa using (continuous_const.add continuous_id').continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < v.1 + 0 by simpa))
  have he (f : Space →L[ℝ] ℝ) (hf : ∀ y : ℝ, f (A.U,y,0) = f (A.limit v)) :
      f (fderiv ℝ A.limit v (1,0,0)) = 0 := by
    apply (f.hasFDerivAt.comp_hasDerivAt 0 (A.limit_rate hv (1,0,0))).unique
    apply (hasDerivAt_const (0:ℝ) (f (A.limit v))).congr_of_eventuallyEq
    filter_upwards [hp] with s hs
    have hv' : Ground t (v + s • ((1,0,0) : Space)) := by simpa [Ground] using hv
    rw [Function.comp_apply,A.flat_formula hd hc hv' hs,hf]
  exact ⟨he fst3 (by intro; rw [A.flat_formula hd hc hv hx]; rfl),
    he trd3 (by intro; rw [A.flat_formula hd hc hv hx]; rfl)⟩

end Model
end Lens
end FastSector

end STLC3
