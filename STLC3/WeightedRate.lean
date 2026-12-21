/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeightedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale Tame.Preparation

variable {κ : Type} {n j k : ℕ} {A : κ → ℝ} {T ε ζ M t : ℝ → ℝ}
    {Z : ℝ → κ → ℕ → ℝ → ℝ} {P : ℝ → κ → ℝ → ℝ}

variable {a b θ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}


def excess (n : ℕ) (Z : ℝ → κ → ℕ → ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (i : κ) (j : ℕ) (t : ℝ → ℝ) :=
  along tiny (fun s => deriv (Z s i j) (t s) -
    α s (t s)*(if j+1 < n+2 then Z s i (j+1) (t s) else 0))

lemma weighted_base {s x : ℝ} (hz : ∀ i j, j < n+2 → AnalyticAt ℝ (Z s i j) x)
    (hp : ∀ i, AnalyticAt ℝ (P s i) x) (A : κ → ℝ) (ζ ε : ℝ → ℝ)
    (i : κ ⊕ Option κ) (hj : j < n+2) :
    AnalyticAt ℝ (weighted n A Z P ζ ε s i j) x := by
  rcases i with i|(_|i)
  · exact (show AnalyticAt ℝ (fun y => Z s i j y * (A i)⁻¹) x from
      (hz i j hj).fun_mul analyticAt_const).congr
        (Eventually.of_forall fun y => by simp [weighted,hj,div_eq_mul_inv])
  · exact analyticAt_const (v := if j = 0 then ζ s/ε s else 0)
  by_cases he : j = 0
  · exact (show AnalyticAt ℝ (fun y => P s i y * (ε s)⁻¹) x from
      (hp i).fun_mul analyticAt_const).congr
        (Eventually.of_forall fun y => by simp [weighted,he,div_eq_mul_inv])
  simp only [show weighted n A Z P ζ ε s (.inr (some i)) j = fun _ => (0:ℝ) from
    funext (fun _ => ite_eq_right he)]
  exact analyticAt_const

lemma weighted_rate (hA : ∀ i, 0 < A i) (he : 0 < along tiny ε)
    (ht : along tiny ε*along tiny ε = along tiny T)
    (hj : j < n+2)
    (hz : ∀ i, along tiny T * excess n Z α i j t ≲ₐ along tiny ε * along tiny M)
    (hp : ∀ i, along tiny (fun s => deriv (P s i) (t s)) ≲ₐ along tiny M)
    (i : κ ⊕ Option κ) :
    along tiny T * ErrorRate (weighted n A Z P ζ ε) α i j t ≲ₐ along tiny ε * along tiny M := by
  rcases i with i|(_|i)
  · have hu : ErrorRate (weighted n A Z P ζ ε) α (.inl i) j t =
        excess n Z α i j t / scalar tiny (A i) := by
      apply along_eq.mpr
      refine Eventually.of_forall fun s => ?_
      change deriv (weighted n A Z P ζ ε s (.inl i) j) (t s) -
        α s (t s)*weighted n A Z P ζ ε s (.inl i) (j+1) (t s) = (_-_) / A i
      rw [show weighted n A Z P ζ ε s (.inl i) j = (fun x => Z s i j x/A i)
        from funext (fun _ => ite_eq_left hj),deriv_div_const]
      by_cases hk : j+1 < n+2 <;> simp only [weighted,hk,ite_true,ite_false] <;> ring
    rw [hu,← mul_div_assoc]
    exact (hz i).over (scalar_unit _ (hA i))
  · have h0 : ErrorRate (weighted n A Z P ζ ε) α (.inr none) j t = 0 := by
      refine along_eq.mpr (Eventually.of_forall fun s => ?_)
      change deriv (fun _ : ℝ => if j = 0 then ζ s/ε s else 0) (t s) -
        α s (t s)*(if j+1 = 0 then ζ s/ε s else 0) = 0
      simp
    rw [h0,mul_zero]; exact no_size _
  cases j with
  | zero =>
    have hr : ErrorRate (weighted n A Z P ζ ε) α (.inr (some i)) 0 t =
        along tiny (fun s => deriv (P s i) (t s)) / along tiny ε := by
      refine along_eq.mpr (Eventually.of_forall fun s => ?_)
      change deriv (fun x => P s i x/ε s) (t s) - α s (t s)*0 = deriv (P s i) (t s) / ε s
      rw [mul_zero,sub_zero,deriv_div_const]
    rw [hr,← ht,mul_assoc,mul_div_cancel₀ _ he.ne']
    exact (hp i).mul_left _
  | succ j =>
    have h0 : ErrorRate (weighted n A Z P ζ ε) α (.inr (some i)) (j+1) t = 0 := by
      refine along_eq.mpr (Eventually.of_forall fun s => ?_)
      change deriv (fun _ : ℝ => (0:ℝ)) (t s) - α s (t s)*0 = 0
      simp
    rw [h0,mul_zero]; exact no_size _

end IntervalChain
end STLC3
