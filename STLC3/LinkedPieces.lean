/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ComparableBlowup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {t : ℕ} {a r : ℝ} {Y : Space → Space}

lemma constant_on_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}
    (hd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt u 0 r)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : u a = u b := by
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun r hr => (hd r hr).differentiableAt)
    (C := 0) (fun r hr => by rw [(hd r hr).deriv,norm_zero]) hb ha
  simpa [sub_eq_zero] using hh

lemma dot3_ext {p q : Space} (h : ∀ v, dot3 p v = dot3 q v) : p = q := by
  exact Prod.ext (by simpa [dot3] using h (1,0,0)) (Prod.ext
    (by simpa [dot3] using h (0,1,0)) (by simpa [dot3] using h (0,0,1)))

namespace Piece
variable {D E G : Piece}

lemma Laws.fixed (h : D.Laws t Y) (hz : D.τ = 0) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    D.q a = D.q b ∧ D.p a = D.p b := by
  refine ⟨constant_on_segment (fun r hr => by simpa [hz] using h.motion r hr) ha hb,
    constant_on_segment (fun r hr => ?_) ha hb⟩
  have he : deriv D.p r = 0 := by
    apply dot3_ext
    intro v
    rw [h.adjoint r hr,hz]
    simp [dot3]
  rw [← he]
  exact (h.dual r hr).differentiableAt.hasDerivAt

lemma linked.skip (he : D.linked E) (hg : E.linked G)
    (h : E.Laws t Y) (hz : E.τ = 0) : D.linked G := by
  obtain ⟨hq,hp⟩ := h.fixed hz (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  exact ⟨he.1.trans (hq.trans hg.1),he.2.trans (hp.trans hg.2)⟩

end Piece
end FastSector

lemma interval_induction {n : ℕ} (P : Fin n → Fin n → Prop) (a b : Fin n)
    (step : ∀ i j, i ∈ Icc a b → j ∈ Icc a b → i < j →
      (∀ k ∈ Ioo i j, P i k ∧ P k j) → P i j) (h : a < b) : P a b := by
  suffices ∀ m : ℕ, ∀ i j : Fin n, i ∈ Icc a b → j ∈ Icc a b → i < j →
      j.val - i.val ≤ m → P i j from
    this _ a b (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h le_rfl
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro i j hi hj he hm
    apply step i j hi hj he
    rintro k ⟨hk,hk'⟩
    have ht : k ∈ Icc a b := ⟨hi.1.trans hk.le,hk'.le.trans hj.2⟩
    exact ⟨ih i k hi ht hk (by omega),ih k j ht hj hk' (by omega)⟩

end STLC3
