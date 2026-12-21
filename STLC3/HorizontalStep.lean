/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CruiseStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}


theorem horizontal_step (R : Row) (η : ℝ) (hC : 1 ≤ C) (ht : |t| < δ)
    (hx : |x| < δ) (hy : |y| < δ) (hxy : x ≤ y) (hτ : y-x ≤ τ) :
    Step R plain (R.zone δ) η C τ 0 (R.place (t,x)) (R.place (t,y)) := by
  have hz (u : ℝ) (hu : |u| < δ) : R.place (t,u) ∈ R.zone δ :=
    R.place_zone (by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact max_lt ht hu)
  rcases hxy.eq_or_lt with he|he
  · exact Or.inl ⟨by rw [he],hz x hx,rfl⟩
  let X := fun s => R.A t+(s+x)
  refine Or.inr ⟨y-x,1,0,fun _ => 1,fun _ => t,X,fun _ => 0,
    ⟨sub_pos.mpr he,hτ⟩,⟨zero_le_one,hC⟩,Or.inl rfl,plain_writes _,?_,?_,?_,
    continuousOn_const,by simp,?_⟩
  · simp [X,Row.place]
  · simp [X,Row.place]
  · intro s hs
    exact hz (s+x) (interval_abs hx hy
      (mem_uIcc_of_le (le_add_of_nonneg_left hs.1) (add_le_of_le_sub_right hs.2)))
  intro s hs
  refine ⟨differentiableAt_const _,?_,?_,?_⟩
  · rw [mul_zero,zero_add,one_mul]
    exact ((hasDerivAt_id' s).add_const x).const_add _
  · rw [mul_zero,add_zero]
    exact hasDerivAt_const _ _
  · simp

lemma Row.zone_mono (R : Row) {δ' : ℝ} (hd : δ ≤ δ') : R.zone δ ⊆ R.zone δ' :=
  fun _ h => ⟨h.1.trans_le hd,h.2.trans_le hd⟩

lemma Row.inBand_iff (R : Row) (p : Pair) :
    R.inBand (R.place p) ↔ p.2 ∈ Icc (R.lo p.1-R.A p.1) (R.hi p.1-R.A p.1) := by
  simp only [Row.inBand,Row.place,Row.band,Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

end Comparison
end STLC3
