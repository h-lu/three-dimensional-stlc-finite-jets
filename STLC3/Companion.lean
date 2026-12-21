/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FunctionalCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-! A companion matrix with a first row that records the quotient.
The identity for the evaluation functional holds at every scalar, even
when the polynomial vanishes or has a multiple root. -/
namespace Companion

abbrev Coeff (d : ℕ) := Fin d → ℝ
abbrev Space (n : ℕ) := ℝ × Coeff (n+1)
abbrev End (n : ℕ) := Space n →L[ℝ] Space n

variable {n d : ℕ}

def ev (t : ℝ) : Coeff d →L[ℝ] ℝ :=
  ∑ i : Fin d, (t^i.val) • ContinuousLinearMap.proj i

lemma ev_apply (t : ℝ) (v : Coeff d) : ev t v = ∑ i, t^i.val * v i := by
  simp [ev]

def poly (c : Coeff d) (t : ℝ) := t^d + ev t c

def shift (n : ℕ) : Coeff (n+1) →L[ℝ] Coeff (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.cons 0 (fun i : Fin n => v i.castSucc)
      map_add' := by
        intro v w
        funext i
        cases i using Fin.cases <;> simp
      map_smul' := by
        intro s v
        funext i
        cases i using Fin.cases <;> simp }

@[simp] lemma shift_zero (v : Coeff (n+1)) : shift n v 0 = 0 := rfl

@[simp] lemma shift_succ (v : Coeff (n+1)) (i : Fin n) :
    shift n v i.succ = v i.castSucc := rfl

def unit (i : Fin (n+1)) : Coeff (n+1) := Pi.single i 1

@[simp] lemma ev_unit (i : Fin (n+1)) (t : ℝ) : ev t (unit i) = t^i.val := by
  rw [ev_apply]
  simp [unit,Pi.single_apply]

lemma shift_unit (i : Fin n) : shift n (unit i.castSucc) = unit i.succ := by
  funext j
  cases j using Fin.cases <;> simp [unit,Pi.single_apply,Ne.symm (Fin.succ_ne_zero i)]

lemma shift_last (n : ℕ) : shift n (unit (Fin.last n)) = 0 := by
  funext j
  cases j using Fin.cases <;> simp [unit]

lemma ev_shift (v : Coeff (n+1)) (t : ℝ) :
    ev t (shift n v) + t^(n+1)*v (Fin.last n) = t * ev t v := by
  rw [ev_apply,Fin.sum_univ_succ,ev_apply,Fin.sum_univ_castSucc (fun i => t^i.val * v i),
    mul_add,Finset.mul_sum]
  simp only [shift_zero,mul_zero,zero_add,shift_succ,Fin.val_last,Fin.val_succ,Fin.val_castSucc]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · ring

def leading (n : ℕ) : Space n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (Fin.last n)).comp (ContinuousLinearMap.snd ℝ _ _)

def basic (n : ℕ) : End n :=
  (leading n).prod ((shift n).comp (ContinuousLinearMap.snd ℝ _ _))

def mark (n : ℕ) : End n :=
  (ContinuousLinearMap.fst ℝ _ _).prod 0

def column (n : ℕ) : Coeff (n+1) →L[ℝ] End n :=
  ((ContinuousLinearMap.smulRightL ℝ (Space n) (Space n)) (leading n)).comp
    (ContinuousLinearMap.inr ℝ _ _)

def matrix (c : Coeff (n+1)) (t : ℝ) : End n := t • mark n + basic n - column n c

lemma matrix_apply (c : Coeff (n+1)) (t : ℝ) (z : Space n) :
    matrix c t z = (t*z.1 + z.2 (Fin.last n),
      shift n z.2 - z.2 (Fin.last n) • c) := by
  change t • (z.1,(0:Coeff (n+1))) + (z.2 (Fin.last n),shift n z.2) -
      z.2 (Fin.last n) • ((0:ℝ),c) = _
  ext <;> simp

def readout (c : Coeff (n+1)) (t : ℝ) : Space n →L[ℝ] ℝ :=
  poly c t • (ContinuousLinearMap.fst ℝ _ _) + (ev t).comp (ContinuousLinearMap.snd ℝ _ _)

lemma readout_apply (c : Coeff (n+1)) (t : ℝ) (z : Space n) :
    readout c t z = poly c t*z.1 + ev t z.2 := rfl

lemma eigen (c : Coeff (n+1)) (t r : ℝ) (z : Space n) :
    readout c t ((r • matrix c t) z) = (r*t)*readout c t z := by
  rw [smul_apply,map_smul,smul_eq_mul,readout_apply,matrix_apply,readout_apply]
  simp only [map_sub,map_smul,smul_eq_mul,poly]
  have hi := ev_shift z.2 t
  linarith [congrArg (r * ·) hi]


def start (n : ℕ) : Space n := (0,unit 0)

@[simp] lemma readout_start (c : Coeff (n+1)) (t : ℝ) : readout c t (start n) = 1 := by
  simp [readout_apply,start]

lemma power (c : Coeff (n+1)) (t : ℝ) (i : Fin (n+1)) :
    (matrix c t ^ i.val) (start n) = (0,unit i) := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero,pow_zero,one_apply_eq_self]; rfl
  | succ i ih =>
    rw [Fin.val_succ,pow_succ',mul_apply_eq_comp,← Fin.val_castSucc i,ih,matrix_apply]
    have he : unit i.castSucc (Fin.last n) = 0 := by
      simp [unit,Ne.symm i.castSucc_ne_last]
    rw [shift_unit]
    simp [he]

lemma power_degree (c : Coeff (n+1)) (t r : ℝ) :
    ((r • matrix c t) ^ (n+1)) (start n) = r^(n+1) • ((1:ℝ),-c) := by
  have h := power c t (Fin.last n)
  rw [Fin.val_last] at h
  rw [smul_pow,smul_apply,pow_succ' (matrix c t),mul_apply_eq_comp,h,matrix_apply,shift_last]
  have he : unit (Fin.last n) (Fin.last n) = 1 := by simp [unit]
  simp [he]

lemma project (c : Coeff (n+1)) (u t r : ℝ) (x y : Space n) (h : x.2 = y.2) :
    ((r • matrix c u) x).2 = ((r • matrix c t) y).2 := by
  rw [smul_apply,smul_apply,matrix_apply,matrix_apply]
  simp [h]

end Companion
end STLC3
