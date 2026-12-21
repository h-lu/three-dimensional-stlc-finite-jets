/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VectorScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {f : Fin n → Domain → E} {i j : Fin n}
    {M : Value tiny} {u v : ℝ → ℝ}

structure Matched (f : Fin n → Domain → E) : Prop where
  analytic : ∀ i w, w ∈ Icc (0:ℝ) 1 → AnalyticAt ℝ (f i) (0,w)
  meet : ∀ i j : Fin n, i.val+1 = j.val →
    (fun s => f i (s,1)) =ᶠ[tiny] (fun s => f j (s,0))

lemma fixed_inside {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : Inside (fun _ => w) :=
  Eventually.of_forall fun _ => hw

namespace Matched

variable (h : Matched f)
include h

lemma start (hm : Solid M)
    (hd : ∀ i w, w ∈ Icc (0:ℝ) 1 → mag tiny (fun s => fractionDr (f i) (s,w)) ≪ₐ M)
    (hij : i ≤ j) : mag tiny (fun s => f j (s,0)-f i (s,0)) ≪ₐ M := by
  have he (k : ℕ) (j : Fin n) (hi : i ≤ j) (hj : j.val ≤ i.val+k) :
      mag tiny (fun s => f j (s,0)-f i (s,0)) ≪ₐ M := by
    induction k generalizing j with
    | zero =>
      have e : i = j := by omega
      subst j
      simp [mag]
    | succ k ih =>
      rcases hi.eq_or_lt with e|e
      · subst j
        simp [mag]
      let a : Fin n := ⟨j.val-1,by omega⟩
      have ha : a.val+1 = j.val := by dsimp [a]; omega
      have hh := strip_travel (h.analytic a) hm (hd a)
        (fixed_inside (right_mem_Icc.mpr zero_le_one))
      have ht : mag tiny (fun s => f j (s,0)-f a (s,1)) ≪ₐ M := by
        rw [mag_diff_eq (h.meet _ _ ha).symm]
        exact no_cost _
      exact mag_step (mag_step ht hh) (ih a (by omega) (by omega))
  exact he n j hij (by omega)

theorem travel (hm : Solid M)
    (hd : ∀ i w, w ∈ Icc (0:ℝ) 1 → mag tiny (fun s => fractionDr (f i) (s,w)) ≪ₐ M)
    (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    mag tiny (fun s => f i (s,u s)-f j (s,v s)) ≪ₐ M := by
  have hh : mag tiny (fun s => f i (s,0)-f j (s,0)) ≪ₐ M := by
    rcases le_total j i with e|e
    · exact h.start hm hd e
    exact mag_rev (h.start hm hd e)
  exact mag_step (strip_travel (h.analytic i) hm (hd i) hu)
    (mag_step hh (mag_rev (strip_travel (h.analytic j) hm (hd j) hv)))

omit [CompleteSpace E] in
lemma highest_at (a : Fin n) : ∃ i, ∃ w ∈ Icc (0:ℝ) 1,
    ∀ j z, z ∈ Icc (0:ℝ) 1 → mag tiny (fun s => f j (s,z)) ≲ₐ mag tiny (fun s => f i (s,w)) := by
  let _ : Nonempty (Fin n × Icc (0:ℝ) 1) := ⟨a,0,left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨⟨i,w,hw⟩,he⟩ := highest (F := fun z : Fin n × Icc (0:ℝ) 1 =>
    fun s => f z.1 (s,z.2)) (fun z => strip_slice (h.analytic _ _ z.2.property))
  exact ⟨i,w,hw,fun j z hz => he (j,⟨z,hz⟩)⟩

end Matched
end Transport
end STLC3
