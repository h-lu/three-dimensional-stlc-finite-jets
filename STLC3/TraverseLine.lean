/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TraverseStop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Traverse
variable {x y z f g k u : ℝ → ℝ} {a b t d r s v w l D C M : ℝ}

variable {p : ℝ → State} {H ρ : ℝ → ℝ} {L : ℝ × ℝ → State}

lemma closed_track {E : Type} [TopologicalSpace E] {K : Set E} {e : E → State}
    {u : ℝ → E} (hc : IsClosed K) (he : ContinuousOn e K)
    (hp : ContinuousOn p (Icc 0 D)) (hu : ContinuousOn u (Icc 0 D)) :
    IsClosed ({s | u s ∈ K ∧ p s = e (u s)} ∩ Icc 0 D) := by
  have ht := (hu.preimage_isClosed_of_isClosed isClosed_Icc hc).isClosed_eq
    (hp.mono inter_subset_left)
    (he.comp' (hu.mono inter_subset_left) (fun _ h => h.2))
  convert ht using 1
  ext s
  exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩

lemma line {e : ℝ → State} (hD : 0 < D) (hab : a < b)
    (he : ContinuousOn e (Icc a b)) (hp : ContinuousOn p (Icc 0 D))
    (hx : ContinuousOn x (Icc 0 D)) (hp₀ : p 0 = e a) (hx₀ : x 0 = a)
    (hv : ∀ s ∈ Icc 0 D, x s ∈ Icc a b → p s = e (x s) →
      (∀ᶠ r in 𝓝 s, p r = e (x r)) ∧
      ∃ d : ℝ, 0 < d ∧ b-a ≤ d*D ∧ HasDerivAt x d s) :
    ∃ s ∈ Ioc 0 D, p s = e b := by
  let P := fun s => x s ∈ Icc a b ∧ p s = e (x s)
  have h₀ : P 0 := by simp [P,hp₀,hx₀,hab.le]
  have hw (s) (hs : s ∈ Ico 0 D) (h : P s) (hlt : x s < b) :
      ∀ᶠ r in 𝓝[>] s, P r := by
    obtain ⟨hi,d,hd,_,hder⟩ := hv _ (Ico_subset_Icc_self hs) h.1 h.2
    filter_upwards [right_pos hder hd,hi.filter_mono nhdsWithin_le_nhds,
      (hder.continuousAt.eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds]
        with r hr he hh
    exact ⟨⟨h.1.1.trans hr.le,hh.le⟩,he⟩
  let F := fun s => (x s-a)*D/(b-a)
  have hc (s) (hs : s ∈ Icc 0 D) (h : P s) (hlt : x s < b) :
      F s ∈ Ico 0 D ∧ ∃ d, 1 ≤ d ∧ HasDerivAt F d s := by
    obtain ⟨_,d,hd,hl,hder⟩ := hv _ hs h.1 h.2
    have h' := sub_pos.mpr hab
    refine ⟨⟨div_nonneg (mul_nonneg (sub_nonneg.mpr h.1.1) hD.le) h'.le,
      (div_lt_iff₀ h').mpr ?_⟩,_,(le_div_iff₀ h').mpr ?_,
      (((hder.sub_const a).mul_const D).div_const (b-a))⟩
    · rw [mul_comm D]
      exact mul_lt_mul_of_pos_right (sub_lt_sub_right hlt _) hD
    · rwa [one_mul]
  obtain ⟨s,hs,ht,hh⟩ := stop hD (closed_track isClosed_Icc he hp hx) h₀
    (hx₀.trans_lt hab) (fun _ _ h => h.1.2) hw hc
  exact ⟨s,hs,(hh _ ⟨hs.1.le,le_rfl⟩).2.trans (congrArg e ht)⟩

end Traverse
end STLC3
