/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LimitTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open MonotoneChart Transport Transport.Sheet
variable {w : PlaneWeight} {t L : ℕ} {s : ℝ} {v u : Space}

def diag3 (a b c : ℝ) : Space →L[ℝ] Space :=
  (a • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((b • ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
     ((c • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

def D (w : PlaneWeight) (t L : ℕ) (s : ℝ) : Space →L[ℝ] Space := diag3 (s^w.x) (s^w.y) (s^(L-t))
def H (t : ℕ) (s : ℝ) : Space →L[ℝ] Space := diag3 1 1 (s^t)

lemma D_eq (w : PlaneWeight) (t L : ℕ) (s : ℝ) (v : Space) :
    w.D t L s v = w.zoom t L (s,v) := rfl

lemma D_full (w : PlaneWeight) (L : ℕ) (s : ℝ) (v : Space) :
    w.D 0 L s v = (s^w.x*v.1,s^w.y*v.2.1,s^L*v.2.2) := rfl

lemma H_eq (t : ℕ) (s : ℝ) (v : Space) : H t s v = (v.1,v.2.1,s^t*v.2.2) := by
  change ((1:ℝ)*v.1,(1:ℝ)*v.2.1,_) = _
  rw [one_mul,one_mul]; rfl

@[simp] lemma H_zero (s : ℝ) (v : Space) : H 0 s v = v := by simp [H_eq]

lemma D_comp (w : PlaneWeight) (ht : t ≤ L) (s : ℝ) (v : Space) :
    w.D t L s (H t s v) = w.D 0 L s v := by
  rw [D_eq,H_eq,D_full]
  simp only [zoom,← mul_assoc,← pow_add,Nat.sub_add_cancel ht]

lemma D_injective (w : PlaneWeight) (t L : ℕ) (hs : s ≠ 0) :
    Function.Injective (w.D t L s) := by
  intro v u h
  simp only [D_eq,zoom,Prod.mk.injEq,mul_right_inj' (pow_ne_zero _ hs)] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

lemma H_an (t : ℕ) (s : ℝ) :
    AnalyticAt ℝ (H t) s := by
  have he : H t = fun s => diag3 1 1 0 + s^t • diag3 0 0 1 := by
    funext a
    ext <;> simp [H_eq,diag3]
  rw [he]
  exact analyticAt_const.fun_add ((analyticAt_id.fun_pow _).fun_smul analyticAt_const)

end FastSector.PlaneWeight

end STLC3
