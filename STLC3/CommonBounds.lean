/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonCompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α β : Type} {u : Ultrafilter α} {v : Ultrafilter β}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : (α × β) × V → ℝ} {p : (α × β) × V → E}
    {q : (α × β) × V → H} {d e : α → ℝ}
    {a b c : α × β → ℝ} {M : α → ℝ} {C : ℝ}

variable {r : (α × β) × ℝ → ℝ} {R : (α × β) × ℝ → ℝ}
    {G : (α × β) × (ℝ × ℝ) → ℝ}

/-- Bounded on one fixed neighbourhood per curve, uniformly in its radius. -/
def CurveBound (u : Ultrafilter α) (v : Ultrafilter β) (f : (α × β) × V → ℝ) :=
  ∀ᶠ i in u, ∃ C, ∀ᶠ z in box v V, |fibre f i z| ≤ C

lemma CurveBound.from_pack (h : ∀ᶠ i in u, Pack v (fibre f i)) : CurveBound u v f := by
  filter_upwards [h] with i hi
  obtain ⟨C,_,hC⟩ := pack_bounded hi
  exact ⟨C,hC⟩

lemma CurveBound.pack [FiniteDimensional ℝ V] (h : CurveBound u v f)
    (hf : CommonForm u v f) : ∀ᶠ i in u, Pack v (fibre f i) := by
  filter_upwards [h,hf.fibre] with i hi hb
  obtain ⟨C,hC⟩ := hi
  exact hb.normalize hC

omit [NormedSpace ℝ V] in
lemma CurveBound.factor (h : CurveBound u v f) :
    ∃ m : α → ℝ, (∀ i, 0 < m i) ∧ (∀ i, m i ≤ 1) ∧
      OnCurves u v (fun z => |m z.1.1 * f z| ≤ 1) := by
  classical
  let P := fun i : α => ∃ C, ∀ᶠ z in box v V, |fibre f i z| ≤ C
  have hh (i : α) : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧
      (P i → ∀ᶠ z in box v V, |m * fibre f i z| ≤ 1) := by
    by_cases hi : P i
    · obtain ⟨C,hC⟩ := hi
      have hd : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
      refine ⟨(max C 1)⁻¹,inv_pos.mpr hd,inv_le_one_of_one_le₀ (le_max_right _ _),fun _ => ?_⟩
      filter_upwards [hC] with z hz
      rw [abs_mul,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd,mul_one]
      exact hz.trans (le_max_left _ _)
    exact ⟨1,one_pos,le_rfl,fun h => (hi h).elim⟩
  choose m hm hm' ha using hh
  exact ⟨m,hm,hm',Eventually.mono h ha⟩

lemma pack_stretch (h : Pack (tower u v) G) (he : ∀ i, 0 < e i)
    (he' : ∀ i, e i ≤ 1) :
    Pack (tower u v) (fun z : (α × β) × ℝ × ℝ => G (z.1,e z.1.1 * z.2.1,z.2.2)) := by
  let W := tower u v
  let w := pack_var W (ℝ × ℝ)
  have hw : Pack W (fun z : (α × β) × ℝ × ℝ => z.2.1) :=
    w.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hy : Pack W (fun z : (α × β) × ℝ × ℝ => z.2.2) :=
    w.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha := pack_scalar (ℝ × ℝ) (u := W) (a := fun i => e i.1) (C := 1)
    (Eventually.of_forall fun i => (abs_of_pos (he i.1)).trans_le (he' _))
  have hz := (ha.mul hw).prod hy
  exact pack_comp h hz (pack_limit hz (by simp))

lemma CommonForm.equation (h : CommonForm u v G) (hb : CurveBound u v G) :
    ∃ d e : α → ℝ, (∀ i, 0 < d i) ∧ (∀ i, 0 < e i) ∧
      Pack (tower u v) (fun z : (α × β) × ℝ × ℝ =>
        e z.1.1 * G (z.1,d z.1.1 * e z.1.1 * z.2.1,d z.1.1 * z.2.2)) := by
  obtain ⟨e,he,he',hh⟩ := hb.factor
  obtain ⟨d,hd,hg⟩ := ((scalar u v _ (fun i => e i.1)).mul h).normalize hh
  refine ⟨d,e,hd,he,(pack_stretch hg he he').congr ?_⟩
  exact Eventually.of_forall fun z => by
    simp only [zoom,Prod.smul_mk,smul_eq_mul,mul_assoc]

end Tame.Preparation
end STLC3
