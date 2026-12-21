/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DrivenChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ℕ → ℝ → E} {α G Q : ℝ → ℝ} {d i : ℕ}
    {a b C e H K L M δ ε η ρ A : ℝ}

variable {κ : Type} [Fintype κ] {f : κ → ℝ → ℝ}
  {Y : κ → ℕ → ℝ → ℝ} {c : κ → ℝ} {x : ℝ}


def vec (f : κ → ℝ) : EuclideanSpace ℝ κ := WithLp.toLp 2 f

lemma rebuild (f : κ → ℝ) [DecidableEq κ] :
    vec f = ∑ i, f i • (PiLp.single 2 i 1 : EuclideanSpace ℝ κ) := by
  ext i
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : κ => ℝ) i
  change f i = p _
  rw [map_sum]
  simp [p,PiLp.single_apply]

lemma vec_norm (v : EuclideanSpace ℝ κ) :
    ‖v‖ ≤ ∑ i, |v i| := by
  classical
  have he : v = vec (fun i => v i) := rfl
  conv_lhs => rw [he,rebuild]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp [norm_smul,PiLp.norm_single]

lemma vec_coord (v : EuclideanSpace ℝ κ) (i : κ) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma vec_upper {v : EuclideanSpace ℝ κ} (h : ∀ i, |v i| ≤ M) :
    ‖v‖ ≤ Fintype.card κ * M := by
  refine (vec_norm _).trans ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_)
  simp

lemma vec_lower [Nonempty κ] (v : EuclideanSpace ℝ κ) :
    ∃ i, ‖v‖ ≤ Fintype.card κ * |v i| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  exact ⟨i,vec_upper (fun j => hi _ (Finset.mem_univ j))⟩

lemma ac_vec (h : ∀ i, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => vec (fun i => f i t)) a b := by
  classical
  have hs (s : Finset κ) : AbsolutelyContinuousOnInterval
      (fun t => ∑ i ∈ s, f i t • (PiLp.single 2 i 1 : EuclideanSpace ℝ κ)) a b := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (contDiff_const (n := 1) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have ht : AbsolutelyContinuousOnInterval
          (fun _ : ℝ => (PiLp.single 2 i 1 : EuclideanSpace ℝ κ)) a b :=
        (contDiff_const (n := 1) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval
      exact ((h i).smul ht).add ih
  simpa only [rebuild] using hs Finset.univ

lemma deriv_vec {g : κ → ℝ} (h : ∀ i, HasDerivAt (f i) (g i) x) :
    HasDerivAt (fun t => vec (fun i => f i t)) (vec g) x := by
  classical
  simp only [rebuild]
  exact HasDerivAt.fun_sum (A := fun i t => f i t • (PiLp.single 2 i 1 : EuclideanSpace ℝ κ))
    (fun i _ => (h i).smul_const _)

end IntervalChain
end STLC3
