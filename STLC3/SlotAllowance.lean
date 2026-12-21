/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotPayment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

variable {D : ℝ → ℝ}


lemma moved_const (B : Slot) (v : ℝ) : B.moved (fun _ => v) = B.atArc (fun _ => v) := by
  simp [moved,Site.move,Point.move,lag,Sheet.offset]

lemma pay_along (B : Slot) (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) :
    along tiny (fun s => B.pay W t (path u s)) = (B.atArc u).val (B.sample W t u) := rfl

namespace Unmarked
variable (h : B.Unmarked u (along tiny D))
include h

lemma allowance (hw : AnalyticAt ℝ W 0)
    (g : (B.atArc u).Letter (B.sample W t u))
    (hd : (B.atArc u).eD (B.sample W t u) ≲ₐ along tiny D) :
    OnStrip.observe u (B.slope (B.pay W t)) ≲ₐ OnStrip.observe u (B.allowance W t D) := by
  change along tiny (fun s => B.slope (B.pay W t) (path u s)) ≲ₐ
    along tiny (fun s => B.allowance W t D (path u s))
  simp only [Slot.allowance,along_add,along_abs,pay_along,Z_zero,balance_along,
    h.toRegular.pay_slope t hw]
  have hf := h.free
  have hp : 0 < (B.atArc u).gap (along tiny D) := hf.nn
  have hz : (B.atArc u).charge (along tiny D) ≲ₐ (B.atArc u).gap (along tiny D) := hf.fee
  have he : (B.atArc u).P ≲ₐ (B.atArc u).gap (along tiny D) := hf.ref_small
  have hw₀ := abs_nonneg ((B.atArc u).val (B.sample W t u))
  have hw₁ := abs_nonneg ((B.atArc u).F (B.sample W t u))
  have hw₂ := abs_nonneg ((B.atArc u).F (B.active u))
  have ha := add_nonneg hw₀ hw₁
  have hb := add_nonneg ha hw₂
  have hc := Scale.last hb hp.le
  have hq := Scale.first hb hp.le
  have ht := (Scale.first ha hw₂).trans hq
  exact h.flow hw g hd (hz.trans hc) (he.trans hc)
    (Dominated.abs_left.mp ((Scale.first hw₀ hw₁).trans ht))
    (Dominated.abs_left.mp ((Scale.last ha hw₂).trans hq))
    (Dominated.abs_left.mp ((Scale.last hw₀ hw₁).trans ht))

lemma admits (hy : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hl : ∀ i, ∀ j : Fin n, B.Level u (Y i) (d i) j.val ∧
      (B.atArc u).eD (B.probe (Y i) (d i) (j.val+1) u) ≲ₐ along tiny D) :
    (B.shifts Y d D n).Admits (path u) := by
  refine ⟨(B.moved u).a (B.active u)/(B.atArc u).σ,?_,?_⟩
  · have he := h.offset.ratio
    have hs := h.core.lower.le
    simp only [Function.comp_def,shifts,along_div,along_mul,along_num]
    exact ⟨div_le_div_of_nonneg_right he.1 hs,div_le_div_of_nonneg_right he.2 hs⟩
  · rintro ⟨i,j⟩
    simp only [Function.comp_def,shifts,along_add,along_div,along_abs,balance_along,
      h.toRegular.Z_slope (d i) j.val (hy i),Z_zero,Z_along]
    exact h.shift (hy i) (hl i j).1 (hl i j).2

end Unmarked

lemma Unmarked.switch (h : B.Unmarked (fun _ => v) (along tiny D)) (hw : AnalyticAt ℝ W 0)
    (g : (B.atArc (fun _ => v)).Letter (B.sample W t (fun _ => v)))
    (hd : (B.atArc (fun _ => v)).eD (B.sample W t (fun _ => v)) ≲ₐ along tiny D)
    (hp : (B.atArc (fun _ => v)).val (B.sample W t (fun _ => v)) ≲ₐ
      (B.atArc (fun _ => v)).charge (along tiny D)) :
    let u := fun _ : ℝ => v
    let A := B.atArc u
    let V := B.active u
    let J := B.sample W t u
    A.pair V J - (A.a V*A.F J-A.a J*A.F V) ≲ₐ A.gap (along tiny D) := by
  have he := h.free.switch h.light (h.other hw g hd) h.paid hp
  rw [moved_const] at he
  exact he

end Slot
end Transport
end STLC3
