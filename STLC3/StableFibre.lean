/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StableBound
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

variable {r s : α × ℝ → ℝ} {w : α × H → V}

lemma Stable.of_factor (hg : Pack u g)
    (he : ∀ᶠ z in box u V, f z = f (z.1,0) * g z) : Stable u f := by
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (u : Filter α))
    fun i => eq_or_ne (f (i,0)) 0) with h|h
  · refine ⟨_,pack_const u V 1,tendsto_const_nhds,?_⟩
    filter_upwards [he,tendsto_fst.eventually h] with z hz h₀
    rw [hz,h₀,zero_mul,zero_mul]
  refine ⟨g,hg,pack_limit hg (tendsto_const_nhds.congr' ?_),he⟩
  filter_upwards [h,(box_zero u V).eventually he] with i hi hh
  apply mul_left_cancel₀ hi
  rwa [mul_one]

lemma Stable.fibre {β : Type} {v : Ultrafilter β} {F : (α × β) × V → ℝ}
    (h : Stable (tower u v) F) :
    ∀ᶠ i in u, Stable v (Preparation.fibre F i) := by
  obtain ⟨G,hG,_,he⟩ := h.factor
  have hh : OnCurves u v (fun z => F z = F (z.1,0) * G z) := by
    apply spread (d := fun _ => 1) (fun _ => one_pos)
    simpa using he
  filter_upwards [hh,pack_fibre hG] with i hi hp
  exact Stable.of_factor hp hi

lemma Stable.unzoom {β : Type} {v : Ultrafilter β} {F : (α × β) × V → ℝ}
    {d : α → ℝ} (hd : ∀ i, 0 < d i) (h : Stable (tower u v) (zoom d F)) :
    ∀ᶠ i in u, Stable v (Preparation.fibre F i) := by
  filter_upwards [h.fibre] with i hi
  obtain ⟨h₁,h₂⟩ := pack_affine V (w := v) (k := fun _ => (d i)⁻¹)
    (Eventually.of_forall fun _ => le_refl _)
  have he := hi.comp h₁ h₂ (Eventually.of_forall fun _ => smul_zero _)
  simpa only [Preparation.fibre,zoom,smul_inv_smul₀ (hd i).ne',Prod.mk.eta] using! he

lemma Stable.zero (h : Stable u f) (he : ∀ᶠ i in u, f (i,0) = 0) :
    ∀ᶠ z in box u V, f z = 0 := by
  obtain ⟨_,_,_,hh⟩ := h.factor
  filter_upwards [hh,tendsto_fst.eventually he] with z hz h₀
  rw [hz,h₀,zero_mul]

end Tame.Preparation
end STLC3
