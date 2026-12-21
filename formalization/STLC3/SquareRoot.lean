/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntegralDriver
public import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Rectangle

abbrev Square := UnitTime × UnitTime

/-- A nonvanishing continuous complex function on the square has
a continuous square root. Lift the initial edge and then the square. -/
theorem root {f : Square → ℂ} (hf : Continuous f) (hz : ∀ x, f x ≠ 0) :
    ∃ g : Square → ℂ, Continuous g ∧ ∀ x, g x ^ 2 = f x := by
  let A := {z : ℂ // z ≠ 0}
  let p : A → A := fun z => ⟨z.val^2,pow_ne_zero _ z.property⟩
  have hp : IsCoveringMap p := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  let H : C(Square,A) := ⟨fun x => ⟨f x,hz x⟩,hf.subtype_mk hz⟩
  let l : C(UnitTime,A) := ⟨fun u => H (0,u),H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  let z := (l 0).val ^ (((2:ℕ):ℂ)⁻¹)
  have he : z^2 = (l 0).val := Complex.cpow_nat_inv_pow _ (by decide)
  have hn : z ≠ 0 := fun h => (l 0).property (by rw [← he,h]; simp)
  let e : A := ⟨z,hn⟩
  have he' : l 0 = p e := Subtype.ext he.symm
  let γ := hp.liftPath l e he'
  have h₀ (u : UnitTime) : H (0,u) = p (γ u) := (congrFun (hp.liftPath_lifts l e he') u).symm
  let G := hp.liftHomotopy H γ h₀
  exact ⟨fun x => (G x).val,continuous_subtype_val.comp G.continuous,
    fun x => congrArg Subtype.val (congrFun (hp.liftHomotopy_lifts H γ h₀) x)⟩

lemma re_ne {z : ℂ} (h : 0 ≤ (z^2).re) (hn : z^2 ≠ 0) : z.re ≠ 0 := by
  intro he
  rw [sq,Complex.mul_re,he] at h
  have hi : z.im = 0 := by nlinarith
  have hh : z = 0 := Complex.ext he hi
  exact hn (by simp [hh])

lemma im_ne {z : ℂ} (h : (z^2).re ≤ 0) (hn : z^2 ≠ 0) : z.im ≠ 0 := by
  intro he
  rw [sq,Complex.mul_re,he] at h
  have hr : z.re = 0 := by nlinarith
  have hh : z = 0 := Complex.ext hr he
  exact hn (by simp [hh])

lemma fixed_sign {f : UnitTime → ℝ} (hf : Continuous f) (he : ∀ x, f x ≠ 0) :
    0 < f 0*f 1 := by
  rcases (he 0).lt_or_gt with ha|ha <;> rcases (he 1).lt_or_gt with hb|hb
  · exact mul_pos_of_neg_of_neg ha hb
  · obtain ⟨x,hx⟩ := intermediate_value_univ 0 1 hf (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨ha.le,hb.le⟩)
    exact (he _ hx).elim
  · obtain ⟨x,hx⟩ := intermediate_value_univ 1 0 hf (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨hb.le,ha.le⟩)
    exact (he _ hx).elim
  exact mul_pos ha hb

lemma two_edges {a b c : ℝ} (h : 0 < a*b) (h' : 0 < b*c) : 0 < a*c := by
  have hh := mul_pos h h'
  rw [show a*b*(b*c) = a*c*b^2 by ring] at hh
  exact pos_of_mul_pos_left hh (sq_nonneg _)

end Rectangle

end STLC3
