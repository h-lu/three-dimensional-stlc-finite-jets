/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpotData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Preparation
variable {p u : ℝ → ℝ} {c : ℝ} {k : ℕ} {M x y : Value tiny}


lemma scalar_nonzero (hc : c ≠ 0) : scalar tiny c ≠ 0 :=
  fun h => hc ((scalar_le.mp h.le).antisymm (scalar_le.mp h.ge))

lemma scalar_lower (hc : c ≠ 0) : 1 ≲ₐ scalar tiny c := by
  rw [← Dominated.abs_right,← along_const,← along_abs]
  exact scalar_unit _ (abs_pos.mpr hc)

lemma scalar_factor (hc : c ≠ 0) (x : Value tiny) : scalar tiny c * x ≍ₐ x :=
  ⟨(scalar_size tiny c).bounded x,by simpa only [one_mul] using (scalar_lower hc).mul_right x⟩

lemma scalar_limit (ht : Tendsto p (tiny : Filter ℝ) (𝓝 c)) :
    along tiny p - scalar tiny c ≪ₐ 1 := by
  rw [← along_const,← along_sub]
  exact infinitesimal.mpr (by simpa using ht.sub_const c)

lemma scalar_equiv (ht : Tendsto p (tiny : Filter ℝ) (𝓝 c)) (hc : c ≠ 0) :
    along tiny p ∼ₐ scalar tiny c := (scalar_limit ht).trans (scalar_lower hc)

lemma eval_equiv (h : Leading k p c) (hc : c ≠ 0)
    (ht : Tendsto u (tiny : Filter ℝ) (𝓝 0)) :
    along tiny (p ∘ u) ∼ₐ scalar tiny c * (along tiny u)^k := by
  obtain ⟨g,hg,rfl,he⟩ := h
  have hh := (scalar_equiv (hg.continuousAt.tendsto.comp ht) hc).mul_right ((along tiny u)^k)
  have eq : along tiny (p ∘ u) = along tiny (g ∘ u) * (along tiny u)^k := by
    rw [mul_comm,← along_pow,← along_mul,along_eq]
    exact ht.eventually he
  rw [eq]
  exact hh

lemma analytic_exponent (h : AnalyticAt ℝ p 0) (hz : p 0 = 0) (hp : along tiny p ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ along tiny (radial p) ∼ₐ scalar tiny k * along tiny p ∧
      along tiny p ≍ₐ grain^k := by
  have hv : ¬ ∀ᶠ s in 𝓝 (0:ℝ), p s = 0 :=
    fun he => hp (along_eq.mpr (he.filter_mono (tiny_le.trans nhdsWithin_le_nhds)))
  obtain ⟨k,c,hc,hk⟩ := Leading.exists_of_nonzero h hv
  have h₀ := hk.positive_degree hc hz
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast h₀.ne'
  have ht := hk.euler h₀
  rw [smul_eq_mul] at ht
  have he : along tiny p ∼ₐ scalar tiny c * grain^k := eval_equiv hk hc tiny_limit
  have he' : along tiny (radial p) ∼ₐ scalar tiny (k*c) * grain^k :=
    eval_equiv ht (mul_ne_zero hn hc) tiny_limit
  rw [show scalar tiny (k*c) = scalar tiny k * scalar tiny c from rfl,mul_assoc] at he'
  exact ⟨k,h₀,he'.trans (he.symm.mul_left _),he.size.trans (scalar_factor hc _)⟩

lemma analytic_rising (h : AnalyticAt ℝ p 0) (hz : p 0 = 0) (hp : 0 < along tiny p) :
    0 < along tiny (radial p) := by
  obtain ⟨k,hk,he,_⟩ := analytic_exponent h hz hp.ne'
  exact he.pos (mul_pos (scalar_pos.mpr (by exact_mod_cast hk)) hp)

end Scale

end STLC3
