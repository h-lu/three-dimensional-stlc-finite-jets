/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiftBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

lemma exclude_algebra {x y : State} {u v m₀ L C : ℝ} (ha : 0 < α) (hd : 0 < d)
    (hα : α*C ≤ 1/2) (hs : d*(L + F.invNorm*(C+1)) ≤ 1/2)
    (he : F.gain α y x < d * (u + v + ‖y-x‖))
    (hm : 0 < m₀) (hp : u + v ≤ L*m₀) (hz : F.Z y = F.Z x - m₀)
    (hy : ‖F.P y - F.P x‖ ≤ C*m₀) : False := by
  have hl := F.coord_bound y x
  rw [hz,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hm] at hl
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left hy m₀) F.invNorm_nonneg
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hp (hl.trans h₁)) hd.le
  unfold Frame.gain at he
  linarith only [he,hz,h₂,mul_le_mul_of_nonneg_left hy ha.le,
    mul_le_mul_of_nonneg_right hα hm.le,mul_le_mul_of_nonneg_right hs hm.le]

/-- The height-decrease exclusion of §12. Each of the two base prices
can be at most a fixed multiple of the proposed decrease. The horizontal
error is measured in the original projection, with either orientation
obtained by the choice of stage. -/
theorem exclusion (h : f.Realizes G.left G.right b c) (hb : α ≤ b)
    (hr : Pieces X F.Z μ R) (hg : G.Reserved (R.many k))
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hα : α*C ≤ 1/2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in two, ∀ τ ∈ Icc 0 r, ∀ y,
      R.many k (τ,w.raised z.1,y) → ∀ m₀ : ℝ, 0 < m₀ →
      w.price z.1 + w.price z.2 ≤ L*m₀ →
      F.Z y = F.Z (w.raised z.2) - m₀ →
      ‖F.P y - F.P (w.raised z.2)‖ ≤ C*m₀ → False := by
  let A := L + F.invNorm*(C+1)
  have ha : 0 < A := add_pos_of_pos_of_nonneg hL (mul_nonneg F.invNorm_nonneg (by positivity))
  have hd : 0 < (1/2:ℝ)/A := by positivity
  obtain ⟨r,hr',hh⟩ := w.lifted_barrier h hb hr hg hd
  refine ⟨r,hr',?_⟩
  filter_upwards [hh] with z hz τ ht y hy m₀ hm hp hZ hP
  exact exclude_algebra G.penalty hd hα (div_mul_cancel₀ (1/2:ℝ) ha.ne').le
    (hz τ ht y hy) hm hp hZ hP

end Visit
end Hierarchy.Family
end STLC3
