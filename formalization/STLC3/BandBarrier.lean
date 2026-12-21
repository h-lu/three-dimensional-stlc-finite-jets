/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarginLower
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


lemma interval_abs {a b c d : ℝ} (ha : |a| < d) (hb : |b| < d) (hc : c ∈ uIcc a b) :
    |c| < d := by
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  rcases mem_uIcc.mp hc with h|h
  · exact abs_lt.mpr ⟨ha₁.trans_le h.1,h.2.trans_lt hb₂⟩
  · exact abs_lt.mpr ⟨hb₁.trans_le h.1,h.2.trans_lt ha₂⟩

lemma interval_box {l : Filter α} {b : α → β} {a p q : α → ℝ} {R : β × Pair → Prop}
    (hb : Tendsto b l (V : Filter β)) (ha : Tendsto a l (𝓝 0))
    (hp : Tendsto p l (𝓝 0)) (hq : Tendsto q l (𝓝 0)) (he : ∀ᶠ z in box V Pair, R z) :
    ∀ᶠ z in l, ∀ w ∈ uIcc (p z) (q z), R (b z,a z,w) := by
  obtain ⟨δ,hδ,h⟩ := box_bound he
  have h₀ : |(0:ℝ)| < δ := by simpa using hδ
  filter_upwards [hb.eventually h,ha.abs.eventually_lt_const h₀,
    hp.abs.eventually_lt_const h₀,hq.abs.eventually_lt_const h₀] with z hz ht hp hq w hw
  exact hz _ (by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt ht (interval_abs hp hq hw))

lemma Track.diff_between (D : Track) (he : D.lift (t,D.ref t) = D.H t)
    {w v : ℝ} (hw : w ∈ uIcc (D.ref t) v) :
    |D.diff (t,w)| ≤ |D.diff (t,v)| := by
  rw [D.diff_eq _ _ he,D.diff_eq _ _ he,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [Real.dist_eq,abs_sub_comm (D.ref t)] using Real.dist_left_le_of_mem_uIcc hw

lemma Band.stay {D : Row} {g : ℝ → ℝ} {a b : ℝ} (h : Band D t)
    (ha : g a ∈ D.band t) (hc : ContinuousOn g (uIcc a b))
    (he : ∀ w ∈ uIcc a b, 3/4*D.fee < D.margin t (g w)) :
    g b ∈ D.band t := by
  constructor
  · by_contra! h'
    obtain ⟨z,hz,hz'⟩ := intermediate_value_uIcc hc (mem_uIcc_of_ge h'.le ha.1)
    exact (he z hz).not_ge (hz'.symm ▸ h.left)
  · by_contra! h'
    obtain ⟨z,hz,hz'⟩ := intermediate_value_uIcc hc (mem_uIcc_of_le ha.2 h'.le)
    exact (he z hz).not_ge (hz'.symm ▸ h.right)

end Comparison
end STLC3
