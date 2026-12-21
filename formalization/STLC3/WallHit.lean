/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HorizontalStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.FirstLevel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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


variable {f g df dg : ℝ → ℝ}

lemma upper_barrier (hw : f 0 ≤ g 0)
    (hf : ∀ t ∈ Icc 0 w, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc 0 w, HasDerivAt g (dg t) t)
    (hd : ∀ t ∈ Icc 0 w, f t = g t → df t < dg t) :
    ∀ t ∈ Icc 0 w, f t ≤ g t :=
  fun _ ht => image_le_of_deriv_right_lt_deriv_boundary'
    (f' := df) (B' := dg)
    (fun t hs => (hf t hs).continuousAt.continuousWithinAt)
    (fun t hs => (hf t (Ico_subset_Icc_self hs)).hasDerivWithinAt) hw
    (fun t hs => (hg t hs).continuousAt.continuousWithinAt)
    (fun t hs => (hg t (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun t hs => hd t (Ico_subset_Icc_self hs)) ht

theorem wall_hit (hw : 0 < w) (h₀ : 0 < f 0) (h₁ : f 0 ≤ g 0)
    (hs : f 0 < k*w)
    (hf : ∀ t ∈ Icc 0 w, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc 0 w, HasDerivAt g (dg t) t)
    (he : ∀ t ∈ Icc 0 w, 0 ≤ g t ∧ -k < dg t)
    (hd : ∀ t ∈ Icc 0 w, f t ∈ Icc 0 (g t) → df t ≤ -k) :
    ∃ u ∈ Ioc 0 w, f u = 0 ∧ ∀ t ∈ Icc 0 u, f t ∈ Icc 0 (g t) := by
  have hub := upper_barrier h₁ hf hg (fun t ht hh =>
    (hd t ht ⟨(he t ht).1.trans_eq hh.symm,hh.le⟩).trans_lt (he t ht).2)
  have hc : ContinuousOn f (Icc 0 w) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hx,h⟩ := System.Cut.first_level (rev := false) hc hw.le h₀.le
  have hr (t : ℝ) (ht : t ∈ Icc 0 u) : f t ∈ Icc 0 (g t) :=
    ⟨h t ⟨ht.1,ht.2.trans hu.2⟩ ht.2,hub t ⟨ht.1,ht.2.trans hu.2⟩⟩
  have hz : f u = 0 := by
    rcases hx with hx|hx
    · change u = w at hx
      subst u
      obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f df hw hc
        (fun t ht => hf t (Ioo_subset_Icc_self ht))
      have ha := hd t (Ioo_subset_Icc_self ht) (hr _ (Ioo_subset_Icc_self ht))
      rw [ht',sub_zero,div_le_iff₀ hw] at ha
      linarith only [ha,(hr w (right_mem_Icc.mpr hw.le)).1,hs]
    exact hx
  exact ⟨u,⟨lt_of_le_of_ne hu.1 (fun h => h₀.ne ((congrArg f h).trans hz).symm),hu.2⟩,hz,hr⟩

end Comparison
end STLC3
