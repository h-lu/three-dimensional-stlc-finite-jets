/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RowsUniform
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


/-- First row Z/A, P/ε and ζ/ε. Extra columns are zero in higher rows. -/
def weighted (n : ℕ) (A : κ → ℝ) (Z : ℝ → κ → ℕ → ℝ → ℝ) (P : ℝ → κ → ℝ → ℝ)
    (ζ ε : ℝ → ℝ) (s : ℝ) : κ ⊕ Option κ → ℕ → ℝ → ℝ
  | .inl i, k, t => if k < n+2 then Z s i k t / A i else 0
  | .inr (some i), k, t => if k = 0 then P s i t / ε s else 0
  | .inr none, k, _ => if k = 0 then ζ s / ε s else 0

lemma weighted_stop (n : ℕ) (A : κ → ℝ) (Z : ℝ → κ → ℕ → ℝ → ℝ)
    (P : ℝ → κ → ℝ → ℝ) (ζ ε : ℝ → ℝ) (s : ℝ) (i : κ ⊕ Option κ) :
    weighted n A Z P ζ ε s i (n+2) = 0 := by
  funext t
  rcases i with i|(_|i) <;> simp [weighted]

lemma weighted_congr {Z' : ℝ → κ → ℕ → ℝ → ℝ} {P' : ℝ → κ → ℝ → ℝ}
    {s x : ℝ} (hz : ∀ i j, Z s i j x = Z' s i j x) (hp : ∀ i, P s i x = P' s i x)
    (i : κ ⊕ Option κ) (k : ℕ) :
    weighted n A Z P ζ ε s i k x = weighted n A Z' P' ζ ε s i k x := by
  rcases i with i|(_|i) <;> simp only [weighted,hz,hp]

namespace History
variable (h : History (weighted n A Z P ζ ε) j t M)
include h

lemma Z_bound (i : κ) (hi : 0 < A i) (hj : j < n+2) (hk : k ≤ j) :
    along tiny (fun s => Z s i k (t s)) ≲ₐ along tiny M := by
  have he := via (h.bound (.inl i) hk)
  simp only [weighted,ite_eq_left (hk.trans_lt hj),along_div,along_const] at he
  have hh := he.mul_bound (scalar_size tiny (A i))
  rwa [div_mul_cancel₀ _ (scalar_pos.mpr hi).ne'] at hh

lemma P_bound (i : κ) (he : 0 < along tiny ε) :
    along tiny (fun s => P s i (t s)) ≲ₐ along tiny ε * along tiny M := by
  have hb := via (h.bound (.inr (some i)) (Nat.zero_le j))
  simp only [weighted,ite_true,along_div] at hb
  have hh := hb.mul_left (along tiny ε)
  rwa [mul_div_cancel₀ _ he.ne'] at hh

lemma fee (he : 0 < along tiny ε) : along tiny ζ ≲ₐ along tiny ε * along tiny M := by
  have hb := via (h.bound (.inr none) (Nat.zero_le j))
  simp only [weighted,ite_true,along_div] at hb
  have hh := hb.mul_left (along tiny ε)
  rwa [mul_div_cancel₀ _ he.ne'] at hh

end History

lemma root_time (ht : 0 < along tiny T) (hs : along tiny T ≪ₐ 1) :
    0 < along tiny (fun s => √(T s)) ∧ along tiny (fun s => √(T s)) ≪ₐ 1 ∧
      along tiny (fun s => √(T s)) * along tiny (fun s => √(T s)) = along tiny T := by
  refine ⟨along_pos.mpr ((along_pos.mp ht).mono fun _ hh => Real.sqrt_pos.mpr hh),
    infinitesimal.mpr ?_,?_⟩
  · simpa using (infinitesimal.mp hs).sqrt
  exact along_eq.mpr ((along_pos.mp ht).mono fun _ hh => Real.mul_self_sqrt hh.le)

end IntervalChain
end STLC3
