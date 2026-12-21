/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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

open Tame.Radius

lemma mag_euler [CompleteSpace E] (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    mag tiny f ≲ₐ mag tiny (radial f) := by
  by_cases hv : ∀ᶠ s in 𝓝 (0:ℝ), f s = 0
  · rw [mag_eq (g := fun _ => 0) (hv.filter_mono (tiny_le.trans nhdsWithin_le_nhds)),
      show mag tiny (fun _ => (0:E)) = 0 from by simp [mag]]
    exact no_size _
  obtain ⟨k,x,hx,hk⟩ := Leading.exists_of_nonzero ha hv
  have hp := hk.positive_degree hx hz
  exact (mag_scale hk).trans (mag_lower (hk.euler hp) (smul_ne_zero
    (by exact_mod_cast hp.ne' : (k:ℝ) ≠ 0) hx))

variable {p r : ℝ → ℝ}

lemma real_radial (ha : AnalyticAt ℝ p 0) : along tiny (radial p) ≲ₐ along tiny p := by
  simpa only [mag_real,Dominated.abs_left,Dominated.abs_right] using mag_radial ha

lemma real_euler (ha : AnalyticAt ℝ p 0) (hz : p 0 = 0) :
    along tiny p ≲ₐ along tiny (radial p) := by
  simpa only [mag_real,Dominated.abs_left,Dominated.abs_right] using mag_euler ha hz

lemma analytic_bound (hp : AnalyticAt ℝ p 0) (hr : AnalyticAt ℝ r 0)
    (ht : along tiny p ≲ₐ along tiny r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), |p s| ≤ C*|r s| := by
  obtain ⟨n,hn⟩ := dominated_iff.mp ht
  have a : one.known p := regular.point.call (tendsto_id.mono_left nhdsWithin_le_nhds) hp
  have b : one.known r := regular.point.call (tendsto_id.mono_left nhdsWithin_le_nhds) hr
  rcases one.dichotomy (one.abs a) (one.mul (one.const (n:ℝ)) (one.abs b)) with h|h
  · exact ⟨n+1,by positivity,h.mono fun s hs =>
      hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))⟩
  obtain ⟨s,hs,he⟩ := (hn.and (h.filter_mono tiny_le)).exists
  exact (he.not_ge hs).elim

end Scale
end STLC3
