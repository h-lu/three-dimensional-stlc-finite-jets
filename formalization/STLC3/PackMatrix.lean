/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

variable [FiniteDimensional ℝ E] {x : α → E}

lemma bounded_limit (hx : ∀ᶠ a in u, ‖x a‖ ≤ C) :
    ∃ v, Tendsto x (u : Filter α) (𝓝 v) := by
  have hh : closedBall (0:E) C ∈ u.map x := hx.mono fun a ha => by
    simpa using ha
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hh
  exact ⟨v,hv⟩

lemma pack_linear {L : α → E →L[ℝ] ℝ} (h : Pack u p) :
    Bulk u (fun z => L z.1 (p z)) := by
  let d := fun a => max 1 ‖L a‖
  have hd (a) : 0 < d a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B := fun a => (d a)⁻¹ • L a
  have hb : ∀ᶠ a in u, ‖B a‖ ≤ 1 := by
    refine Eventually.of_forall fun a => ?_
    rw [show B a = (d a)⁻¹ • L a from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hd a)),
      inv_mul_le_iff₀ (hd a),mul_one]
    exact le_max_right _ _
  obtain ⟨_,ht⟩ := bounded_limit hb
  refine ⟨d,_,pack_apply (pack_param V ht) h,?_⟩
  exact Eventually.of_forall fun z => by
    simp only [B,smul_apply,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (hd z.1).ne',one_mul]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]

/-- Entries of the matrix may diverge. Boundedness of the resulting
field on one fixed neighbourhood is sufficient for all derivative bounds. -/
theorem pack_matrix (L : α → E →L[ℝ] H) (hp : Pack u p)
    (hb : ∀ᶠ z in box u V, ‖L z.1 (p z)‖ ≤ C) :
    Pack u (fun z => L z.1 (p z)) := by
  let b := Module.finBasis ℝ H
  let N := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  have hi (j) : Pack u (fun z => b.repr (L z.1 (p z)) j • b j) := by
    have hh : ∀ᶠ z in box u V, |N j (L z.1 (p z))| ≤ ‖N j‖ * C := by
      filter_upwards [hb] with z hz
      rw [← Real.norm_eq_abs]
      exact ((N j).le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    have h := (pack_linear (L := fun a => (N j).comp (L a)) hp).normalize hh
    exact h.linear (ContinuousLinearMap.toSpanSingleton ℝ (b j))
  simpa only [b.sum_repr] using Form.sum tendsto_snd Finset.univ hi

end Tame.Preparation
end STLC3
