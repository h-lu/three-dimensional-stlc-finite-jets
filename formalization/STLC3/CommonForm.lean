/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackFibre
import Mathlib.Analysis.Calculus.Deriv.CompMul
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

/-- Finite analytic representation up to a scalar. The width is
allowed to depend on the curve, but must be fixed before its radius. -/
def CommonForm (u : Ultrafilter α) (v : Ultrafilter β) (f : (α × β) × V → ℝ) :=
  ∃ d : α → ℝ, (∀ i, 0 < d i) ∧ Bulk (tower u v) (zoom d f)

namespace CommonForm

lemma of_bulk (h : Bulk (tower u v) f) : CommonForm u v f := by
  exact ⟨fun _ => 1,fun _ => one_pos,h.congr (Eventually.of_forall fun z => by simp [zoom])⟩

lemma scalar (u : Ultrafilter α) (v : Ultrafilter β) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a : α × β → ℝ) :
    CommonForm u v (fun z : (α × β) × V => a z.1) :=
  of_bulk (Bulk.scalar _ _ _)

lemma coord (u : Ultrafilter α) (v : Ultrafilter β) :
    CommonForm u v (@Prod.snd (α × β) ℝ) :=
  of_bulk (bulk (pack_var _ _))

lemma at_width (h : CommonForm u v f) (hd : ∀ i, 0 < d i) :
    ∃ e : α → ℝ, (∀ i, 0 < e i) ∧ (∀ i, e i ≤ d i) ∧ Bulk (tower u v) (zoom e f) := by
  obtain ⟨s,hs,hf⟩ := h
  exact ⟨fun i => min (s i) (d i),fun i => lt_min (hs _) (hd _),fun _ => min_le_right _ _,
    hf.shrink (fun i => lt_min (hs i) (hd i)) (fun _ => min_le_left _ _)⟩

lemma pair (h : CommonForm u v f) (h' : CommonForm u v g) :
    ∃ d : α → ℝ, (∀ i, 0 < d i) ∧ Bulk (tower u v) (zoom d f) ∧
      Bulk (tower u v) (zoom d g) := by
  obtain ⟨d,hd,hf⟩ := h
  obtain ⟨e,he,hle,hg⟩ := h'.at_width hd
  exact ⟨e,he,hf.shrink he hle,hg⟩

lemma add (h : CommonForm u v f) (h' : CommonForm u v g) :
    CommonForm u v (fun z => f z + g z) := by
  obtain ⟨d,hd,hf,hg⟩ := h.pair h'
  exact ⟨d,hd,hf.add hg⟩

lemma sub (h : CommonForm u v f) (h' : CommonForm u v g) :
    CommonForm u v (fun z => f z - g z) := by
  obtain ⟨d,hd,hf,hg⟩ := h.pair h'
  exact ⟨d,hd,hf.sub hg⟩

lemma mul (h : CommonForm u v f) (h' : CommonForm u v g) :
    CommonForm u v (fun z => f z * g z) := by
  obtain ⟨d,hd,hf,hg⟩ := h.pair h'
  exact ⟨d,hd,hf.mul hg⟩

lemma congr (h : CommonForm u v f) (he : OnCurves u v (fun z => f z = g z)) :
    CommonForm u v g := by
  obtain ⟨d,hd,hf⟩ := h
  obtain ⟨e,he,hle,hg⟩ := narrow he hd
  exact ⟨e,he,(hf.shrink he hle).congr hg⟩

lemma fibre (h : CommonForm u v f) :
    ∀ᶠ i in u, Bulk v (Preparation.fibre f i) := by
  obtain ⟨d,hd,hf⟩ := h
  filter_upwards [hf.fibre] with i hi
  obtain ⟨h₁,h₂⟩ := pack_affine V (w := v) (k := fun _ => (d i)⁻¹)
    (Eventually.of_forall fun _ => le_refl _)
  exact (hi.comp h₁ h₂).congr (Eventually.of_forall fun z => by
    simp [Preparation.fibre,zoom,smul_inv_smul₀ (hd i).ne'])

lemma normalize [FiniteDimensional ℝ V] (h : CommonForm u v f)
    (hc : OnCurves u v (fun z => |f z| ≤ C)) :
    ∃ d : α → ℝ, (∀ i, 0 < d i) ∧ Pack (tower u v) (zoom d f) := by
  obtain ⟨d,hd,hf⟩ := h
  obtain ⟨e,he,hle,hg⟩ := narrow hc hd
  exact ⟨e,he,(hf.shrink he hle).normalize hg⟩

lemma dot {r : (α × β) × ℝ → ℝ} (h : CommonForm u v r) :
    CommonForm u v (Preparation.dot r) := by
  obtain ⟨d,hd,hf⟩ := h
  refine ⟨d,hd,((Bulk.scalar _ _ (fun z : α × β => (d z.1)⁻¹)).mul hf.dot).congr ?_⟩
  apply Eventually.of_forall
  intro z
  change (d z.1.1)⁻¹ * deriv (fun t => r (z.1,d z.1.1*t)) z.2 =
    deriv (fun t => r (z.1,t)) (d z.1.1*z.2)
  rw [deriv_comp_mul_left _ (fun t => r (z.1,t)),smul_eq_mul,inv_mul_cancel_left₀ (hd _).ne']

end CommonForm
end Tame.Preparation
end STLC3
