/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}

namespace ArcRate
variable (h : ArcRate f p)
include h


lemma ends (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N) (hu : u ∈ Icc (0:ℝ) 1) :
    N ≲ₐ |arc f 0| + |arc f 1| ∧ arc f u ≲ₐ |arc f 0| + |arc f 1| := by
  have ht := (h.advance hd).lower.trans ((right_abs _ _).sub (left_abs _ _))
  exact ⟨ht,add_diff ((h.bound (fun _ hw => (hd _ hw).upper)
    hu (left_mem_Icc.mpr zero_le_one)).trans ht) (left_abs _ _)⟩

lemma traverse (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : u < v) :
    arc f v - arc f u ∼ₐ scalar tiny (v-u)*N := by
  have hp : 1 ≲ₐ scalar tiny (v-u) := scalar_unit _ (sub_pos.mpr he)
  exact (h.affine (fun _ hw => (hd _ hw).error) hv hu).trans
    (by simpa only [one_mul] using hp.mul_right N)

lemma increasing (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N) (hp : 0 < N) :
    StrictMonoOn (arc f) (Icc (0:ℝ) 1) :=
  fun _ hu _ hv he => sub_pos.mp ((h.traverse hd hu hv he).pos
    (mul_pos (scalar_pos.mpr (sub_pos.mpr he)) hp))

lemma decreasing (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N) (hp : N < 0) :
    StrictAntiOn (arc f) (Icc (0:ℝ) 1) :=
  fun _ hu _ hv he => sub_neg.mp ((h.traverse hd hu hv he).neg
    (mul_neg_of_pos_of_neg (scalar_pos.mpr (sub_pos.mpr he)) hp))

end ArcRate
end Taylor

end STLC3
