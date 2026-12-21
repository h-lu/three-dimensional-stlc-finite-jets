/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LimitPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight
variable {m : ℕ} {X₀ : System m} {H₀ : Fan F X₀} {V : View H₀} {C : Lens V}
    {i : Label m} {s : ℝ}
variable {T : ℝ}

lemma euler_product {u v : ℝ → ℝ} {i : ℕ} {a b : ℝ}
    (hu : Leading i u a) (hv : Leading (L-i) v b) (hi : 0 < i) (he : i ≤ L) :
    Leading L (fun s => radial u s * v s) (i*a*b) := by
  have hh := (hu.euler hi).smul hv
  rw [Nat.add_sub_of_le he] at hh
  exact hh

namespace Normalized
variable (h : A.Normalized F w 0 L)
include h

lemma euler (hr : r ∈ Icc (0:ℝ) 1) (ha : AnalyticAt ℝ A.q (0,r))
    (hc : along tiny (fun s => A.pairing s (s,r)) ≪ₐ grain^L) (T : ℝ) :
    let D := A.piece F w 0 L T
    (w.x:ℝ) * (D.q r).1 * (D.p r).1 + w.y * (D.q r).2.1 * (D.p r).2.1 +
      L * (D.q r).2.2 = 0 := by
  have hx := euler_product (h.x.lead hr) (h.p.lead hr) w.positive (w.sorted.trans h.size)
  have hy := euler_product (h.y.lead hr) (h.q.lead hr) w.ypos h.size
  have hv : Leading (L-L) (fun s => A.H F (s,r)) 1 := by
    rw [Nat.sub_self,← h.hv r hr]
    exact Leading.of_analytic (slice_an (h.top _ hr))
  have hz := euler_product (L := L) (i := L) (h.z.lead hr) hv
    (w.ypos.trans_le h.size) le_rfl
  have hh := (hx.add hy).add hz
  rw [mul_one] at hh
  apply (Taylor.faint_iff hh).mp
  rw [pairing_arc ha F] at hc
  rw [along_add,along_add,along_mul,along_mul,along_mul]
  exact hc

lemma radial_laws (hr : r ∈ Icc (0:ℝ) 1) (ha : AnalyticAt ℝ A.q (0,r))
    (hc : along tiny (fun s => A.pairing s (s,r)) ≪ₐ grain^L) (T : ℝ) :
    let D := A.piece F w 0 L T
    (D.q r).1 * (D.p r).1 + w.ratio w.y * (D.q r).2.1 * (D.p r).2.1 +
      w.ratio L * (D.q r).2.2 = 0 := by
  have he := h.euler hr ha hc T
  have hx : (w.x:ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  dsimp only at he ⊢
  unfold ratio
  field_simp
  linarith

end Normalized
end Transport.Sheet

end STLC3
