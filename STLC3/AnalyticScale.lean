/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnmarkedCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.Division
public import STLC3.LeadCompare

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
open Tame.Preparation
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : ℝ → E} {x : E} {k n : ℕ} {M N : Value tiny}

/-- The positive parameter as an element of the ordered field of germs. -/
def grain := along tiny id

lemma grain_pos : 0 < grain := along_pos.mpr tiny_pos
lemma grain_small : grain ≪ₐ 1 := infinitesimal.mpr tiny_limit

omit [NormedSpace ℝ E] in
section
lemma mag_eq (h : f =ᶠ[tiny] g) : mag tiny f = mag tiny g :=
  along_eq.mpr (h.mono fun _ e => congrArg norm e)

lemma mag_const (x : E) : mag tiny (fun _ => x) ≲ₐ 1 := scalar_size tiny ‖x‖

lemma mag_limit (h : Tendsto f (tiny : Filter ℝ) (𝓝 x)) : mag tiny f ≲ₐ 1 := by
  have he : ∀ᶠ s in tiny, ‖f s‖ ≤ ‖x‖+1 :=
    (h.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))).mono fun _ e => e.le
  exact (below (mag_nn _ _) (mag_bound he)).trans (scalar_size _ _)

lemma mag_unit (h : Tendsto f (tiny : Filter ℝ) (𝓝 x)) (hx : x ≠ 0) :
    1 ≲ₐ mag tiny f := by
  have he : 0 < ‖x‖/2 := half_pos (norm_pos_iff.mpr hx)
  exact (scalar_unit tiny he).trans (below (scalar_pos.mpr he).le
    (along_le.mpr ((h.norm.eventually_const_lt
      (half_lt_self (norm_pos_iff.mpr hx))).mono fun _ hs => hs.le)))

lemma mag_small : mag tiny f ≪ₐ 1 ↔ Tendsto f (tiny : Filter ℝ) (𝓝 0) :=
  infinitesimal.trans tendsto_zero_iff_norm_tendsto_zero.symm

end
lemma mag_scale (h : Leading k f x) : mag tiny f ≲ₐ grain^k := by
  obtain ⟨g,hg,_,he⟩ := h
  rw [mag_eq (he.filter_mono (tiny_le.trans nhdsWithin_le_nhds)),mag_smul,← show grain^k = along tiny (fun s => s^k) from (along_pow tiny id k).symm]
  exact (Dominated.abs_left.mpr (same _)).mul_bound
    (mag_limit (hg.continuousAt.tendsto.comp tiny_limit))

lemma mag_lower (h : Leading k f x) (hx : x ≠ 0) : grain^k ≲ₐ mag tiny f := by
  obtain ⟨g,hg,rfl,he⟩ := h
  rw [mag_eq (he.filter_mono (tiny_le.trans nhdsWithin_le_nhds)),mag_smul,← show grain^k = along tiny (fun s => s^k) from (along_pow tiny id k).symm,
    abs_of_pos (pow_pos grain_pos _)]
  have hh := (mag_unit (hg.continuousAt.tendsto.comp tiny_limit) hx).mul_left (grain^k)
  rwa [mul_one] at hh

lemma mag_radial [CompleteSpace E] (h : AnalyticAt ℝ f 0) :
    mag tiny (radial f) ≲ₐ mag tiny f := by
  by_cases hz : ∀ᶠ s in 𝓝 (0:ℝ), f s = 0
  · have he : radial f =ᶠ[tiny] (fun _ => 0) := by
      filter_upwards [tiny_limit.eventually (eventually_eventually_nhds.mpr hz)] with s hs
      have hg : f =ᶠ[𝓝 s] fun _ => 0 := hs
      simp [radial,hg.deriv_eq]
    rw [mag_eq he,show mag tiny (fun _ => (0:E)) = 0 from by simp [mag]]
    exact no_size _
  obtain ⟨k,v,hv,hk⟩ := Leading.exists_of_nonzero h hz
  rcases k.eq_zero_or_pos with rfl|he
  · exact (mag_limit (show Tendsto (radial f) (tiny : Filter ℝ) (𝓝 (radial f 0)) from
      (analyticAt_id.smul h.deriv).continuousAt.tendsto.comp tiny_limit)).trans
      (by simpa only [pow_zero] using mag_lower hk hv)
  exact (mag_scale (hk.euler he)).trans (mag_lower hk hv)

end Scale
end STLC3
