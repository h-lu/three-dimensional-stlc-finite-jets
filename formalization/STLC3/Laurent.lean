/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Ramified

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

namespace Radius

variable {K : Base l}

/-- A nonzero convergent Laurent–Puiseux germ on the positive half-line,
with denominator d and leading numerator k. -/
def Laurent (f : ℝ → ℝ) (d : ℕ) (k : ℤ) :=
  0 < d ∧ ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), f (s^d) = s^k * u s

def Vanishes (f : ℝ → ℝ) := ∀ᶠ s in 𝓝[>] (0:ℝ), f s = 0

variable {d e : ℕ} {k : ℤ} {f : ℝ → ℝ}

lemma Ramified.laurent {F : α × ℝ → ℝ} (h : Ramified K F d k) :
    ∀ᶠ x in l, Laurent (fun r => F (x,r)) d k := by
  obtain ⟨hd,P,_,_,_,p,G,_,_,hh⟩ := h
  filter_upwards [hh] with x hx
  exact ⟨hd,fun s => G (p x,s),hx.1.comp (analyticAt_const.prod analyticAt_id),
    hx.2.1,hx.2.2⟩

lemma Laurent.reindex (h : Laurent f d k) (he : 0 < e) :
    Laurent f (d*e) ((e:ℤ)*k) := by
  obtain ⟨hd,u,hu,h₀,hh⟩ := h
  refine ⟨Nat.mul_pos hd he,fun t => u (t^e),
    hu.comp_of_eq (analyticAt_id.fun_pow e) (zero_pow he.ne'),
    by simpa only [zero_pow he.ne'] using h₀,?_⟩
  filter_upwards [(powers he).eventually hh] with s hs
  rw [Nat.mul_comm,pow_mul,hs,zpow_mul,zpow_natCast]

lemma Laurent.nonzero (h : Laurent f d k) : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≠ 0 := by
  obtain ⟨hd,u,hu,h₀,hh⟩ := h
  apply RayHeight.small_powers hd
  filter_upwards [hh,(hu.continuousAt.eventually_ne h₀).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hne hp
  rw [hs]
  exact mul_ne_zero (zpow_ne_zero _ (show 0 < s from hp).ne') hne

lemma Laurent.scaled (h : Laurent f d k) : ∃ a : ℝ, a ≠ 0 ∧
    Tendsto (fun r => f r / r ^ ((k:ℝ)/d)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  obtain ⟨hd,u,hu,h₀,hh⟩ := h
  refine ⟨u 0,h₀,?_⟩
  have ht := hu.continuousAt.tendsto.comp
    ((RayHeight.root_near hd).mono_right nhdsWithin_le_nhds)
  apply ht.congr'
  apply RayHeight.small_powers hd
  filter_upwards [hh,self_mem_nhdsWithin] with s hs hp
  change 0 < s at hp
  dsimp only [Function.comp_apply]
  rw [RayHeight.pow_root hd hp.le,hs,← Real.rpow_natCast_mul hp.le,
    mul_div_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity),Real.rpow_intCast,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ hp.ne')]

end Radius
end Tame
end STLC3
