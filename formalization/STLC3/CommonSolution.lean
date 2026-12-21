/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonBounds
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

def unscale (d e : α → ℝ) (r : (α × β) × ℝ → ℝ) (z : (α × β) × ℝ) :=
  d z.1.1 * r (z.1,(d z.1.1 * e z.1.1)⁻¹ * z.2)

lemma unscale_zoom (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (r : (α × β) × ℝ → ℝ) (z : (α × β) × ℝ) :
    zoom (fun i => d i * e i) (unscale d e r) z = d z.1.1 * r z := by
  simp only [zoom,unscale,smul_eq_mul,inv_mul_cancel_left₀ (mul_pos (hd _) (he _)).ne']

lemma unscale_pack (h : Pack (tower u v) r) (d e : α → ℝ) :
    ∀ᶠ i in u, Pack v (fibre (unscale d e r) i) := by
  filter_upwards [pack_fibre h] with i hi
  obtain ⟨h₁,h₂⟩ := pack_affine ℝ (w := v) (k := fun _ => (d i*e i)⁻¹)
    (Eventually.of_forall fun _ => le_refl _)
  exact (pack_const v ℝ (d i)).mul (pack_comp hi h₁ h₂)

lemma unscale_deriv {z : (α × β) × ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (h : HasDerivAt (fun t => r (z.1,t)) (e z.1.1 *
      G (z.1,d z.1.1 * e z.1.1 * z.2,d z.1.1 * r z)) z.2) :
    HasDerivAt (fun t => unscale d e r (z.1,t))
      (G (z.1,d z.1.1 * e z.1.1 * z.2,d z.1.1 * r z))
        (d z.1.1 * e z.1.1 * z.2) := by
  let s := d z.1.1 * e z.1.1
  have hs : s ≠ 0 := (mul_pos (hd _) (he _)).ne'
  have h₁ : HasDerivAt (fun t => s⁻¹ * t) s⁻¹ (s*z.2) := by
    simpa using (hasDerivAt_id' (s*z.2)).const_mul s⁻¹
  have h₃ := (h.comp_of_eq (s*z.2) h₁ (inv_mul_cancel_left₀ hs _).symm).const_mul (d z.1.1)
  rw [← mul_assoc,← mul_assoc,show d z.1.1 * e z.1.1 = s from rfl,
    mul_right_comm s, mul_inv_cancel₀ hs,one_mul] at h₃
  exact h₃

/-- A family of equations may have different bounds on different
curves. Solve them with time widths chosen before the radii. -/
theorem CommonForm.solution (h : CommonForm u v G) (hb : CurveBound u v G) :
    ∃ r : (α × β) × ℝ → ℝ, CommonForm u v r ∧ SmallArg u v r ∧
      (∀ᶠ i in u, Pack v (Preparation.fibre r i)) ∧
      OnCurves u v (fun z => HasDerivAt (fun t => r (z.1,t)) (G (z.1,z.2,r z)) z.2) := by
  obtain ⟨d,e,hd,he,hg⟩ := h.equation hb
  obtain ⟨r,hr,_,h₀,hD⟩ := pack_solution hg
  have hp := unscale_pack hr d e
  let s := fun i => d i * e i
  have hs (i) : 0 < s i := mul_pos (hd _) (he _)
  refine ⟨unscale d e r,⟨s,hs,?_⟩,SmallArg.of_pack hp ?_,hp,spread hs ?_⟩
  · apply ((Bulk.scalar _ _ (fun i : α × β => d i.1)).mul (bulk hr)).congr
    exact Eventually.of_forall fun z => (unscale_zoom hd he r z).symm
  · filter_upwards [h₀] with a ha
    simp [unscale,ha]
  filter_upwards [hD] with z hz
  have hh := unscale_zoom hd he r z
  change unscale d e r (z.1,s z.1.1 • z.2) = _ at hh
  rw [hh]
  exact unscale_deriv hd he hz

end Tame.Preparation
end STLC3
