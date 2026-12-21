/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LeadingJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
variable {F A : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {d m k : ℕ} {x y r : ℝ}

lemma negligible (h : ∀ᶠ r in 𝓝[>] (0:ℝ), |f r| ≤ r^(k+1)) :
    Tendsto (fun r => f r/r^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_id'.mpr nhdsWithin_le_nhds)
  filter_upwards [h,self_mem_nhdsWithin] with r hr hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp k),div_le_iff₀ (pow_pos hp k),
    id_eq,mul_comm,← pow_succ]
  exact hr

lemma negligible_le (h : Tendsto (fun r => f r/r^k) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |f r| ≤ r^k := by
  have ht := h.abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos,self_mem_nhdsWithin] with r hr hp
  rw [abs_div,abs_of_pos (pow_pos hp k),div_le_iff₀ (pow_pos hp k),one_mul] at hr
  exact hr

lemma specialize_order (hr : 0 < r) (hd : 0 < d)
    (h : ∀ x ∈ Ioo 0 r, Extends F d m A x) (hx : x ∈ Ioo 0 r)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), |f t - F (y,t)| ≤ t^(k+1)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |f t - F (x,t)| ≤ t^k := by
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  let I := Ioo (0:ℝ) (min δ r)
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr (lt_min hδ hr)
  have h₁ : I ⊆ Ioo 0 δ := Ioo_subset_Ioo le_rfl (min_le_left ..)
  have h₂ : I ⊆ Ioo 0 r := Ioo_subset_Ioo le_rfl (min_le_right ..)
  have ht (z : ℝ) (hz : z ∈ I) :=
    negligible (f := fun t => f t-F (z,t)) (he (h₁ hz))
  have hv (z : ℝ) (hz : z ∈ I) :=
    ((h y (h₂ hy)).equal_jets (h z (h₂ hz)) hd (k := k)).mp
      (by simpa only [← sub_div,sub_sub_sub_cancel_left,sub_zero] using (ht z hz).sub (ht y hy))
  have hh := ((h y (h₂ hy)).equal_jets (h x hx) hd (k := k)).mpr (by
    intro n hn
    have hc : AnalyticOnNhd ℝ (coefficient A n) (Ioo 0 r) := fun z hz => (h z hz).coeff n
    apply Eq.symm
    apply hc.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => coefficient A n y) (fun _ _ => analyticAt_const)
      isPreconnected_Ioo (h₂ hy) _ hx
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (hv z hz n hn).symm)
  apply negligible_le
  simpa only [← add_div,sub_add_sub_cancel,add_zero] using (ht y hy).add hh

/-- Fix the parameter before specifying any function, order or
interval on which that order of agreement is known. -/
theorem specialize (h : Func F) :
    ∃ x : ℝ, 0 < x ∧ ∀ (f : ℝ → ℝ) (k : ℕ),
      (∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), |f t-F (y,t)| ≤ t^(k+1)) →
      ∀ᶠ t in 𝓝[>] (0:ℝ), |f t-F (x,t)| ≤ t^k := by
  obtain ⟨r,hr,d,hd,m,A,he⟩ := interval (F₀ := fun _ : Unit => F) (fun _ => h)
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hr
  exact ⟨x,hx.1,fun _ _ => specialize_order hr hd (fun y hy => he y hy ()) hx⟩

end Tame.Radius
end STLC3
