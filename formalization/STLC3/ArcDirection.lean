/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideRun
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



def Direct (d : ℝ) (p : ℝ → Value tiny) :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, 0 < d*(v-u) → p u < p v

lemma Direct.mono {d : ℝ} (hd : Direct d p) (hn : d ≠ 0)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : 0 ≤ d*(v-u)) :
    p u ≤ p v := by
  rcases he.eq_or_lt with hh|hh
  · rw [sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hn)]
  exact (hd _ hu _ hv hh).le

namespace ArcRate
variable (h : ArcRate f p)
include h

lemma displacement (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : v ≠ u) :
    arc f v - arc f u ∼ₐ scalar tiny (v-u)*N :=
  (h.affine (fun _ hw => (hd _ hw).error) hv hu).trans (scalar_factor (sub_ne_zero.mpr he) _).2

lemma direct {d : ℝ} (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N)
    (hp : 0 < scalar tiny d * N) : Direct d (arc f) := by
  intro u hu v hv he
  have hn := (mul_ne_zero_iff.mp he.ne').2
  have ha : 0 < scalar tiny d * scalar tiny (v-u) := scalar_pos.mpr he
  apply sub_pos.mp
  apply (h.displacement hd hu hv (sub_ne_zero.mp hn)).pos
  rcases mul_pos_iff.mp hp with h₁|h₁ <;> rcases mul_pos_iff.mp ha with h₂|h₂
  · exact mul_pos h₂.2 h₁.2
  · exact (not_lt_of_ge h₁.1.le h₂.1).elim
  · exact (not_lt_of_ge h₂.1.le h₁.1).elim
  exact mul_pos_of_neg_of_neg h₂.2 h₁.2

lemma proportional (hg : ArcRate g q)
    (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N)
    (he : ∀ w ∈ Icc (0:ℝ) 1, q w ≲ₐ N)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    arc g v - arc g u ≲ₐ arc f v - arc f u := by
  by_cases hh : v = u
  · rw [hh,sub_self]; exact no_size _
  exact (hg.bound he hv hu).trans ((scalar_factor (sub_ne_zero.mpr hh) _).2.trans
    (h.displacement hd hu hv hh).lower)

end ArcRate
end Taylor

end STLC3
