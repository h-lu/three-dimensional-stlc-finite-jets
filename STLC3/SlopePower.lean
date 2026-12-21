/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlopeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Radius

lemma secant_bound_of_extrema {a b δ c K : ℝ} {f : ℝ → ℝ}
    (h : SecantBound f (Icc a b) K) (hab : a < b)
    (hl : |sInf (slopes f (Icc a b))-c| ≤ δ) (hu : |sSup (slopes f (Icc a b))-c| ≤ δ) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y-c*(x-y)| ≤ δ*|x-y| := by
  obtain ⟨_,h₁,h₂,_⟩ := slope_bounds h hab
  have he {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : y < x) :
      |f x-f y-c*(x-y)| ≤ δ*|x-y| := by
    let v := (f x-f y)/(x-y)
    have hv : v*(x-y) = f x-f y := div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'
    have hm : v ∈ slopes f (Icc a b) := ⟨(y,x),hy,hx,hxy,hv⟩
    have hh : |v-c| ≤ δ := abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1,csInf_le h₁ hm],
      by linarith only [(abs_le.mp hu).2,le_csSup h₂ hm]⟩
    rw [← hv,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · rw [show f x-f y-c*(x-y) = -(f y-f x-c*(y-x)) from by ring,abs_neg,abs_sub_comm x y]
    exact he hy hx hxy
  · simp
  exact he hx hy hxy

theorem slope_power {I : ℝ → Set ℝ} {K : ℝ} {F : (E × ℝ) × ℝ → ℝ} (hf : Func F)
    (hi : Rel (fun p : ℝ × ℝ => p.2 ∈ I p.1))
    (hn : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ a b, a < b ∧ I r = Icc a b)
    (hk : 0 ≤ K) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ x : E,
      (∀ᶠ r in 𝓝[>] (0:ℝ), SecantBound (fun z => F ((x,r),z)) (I r) K) →
      (∀ c, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ I r, ∀ v ∈ I r,
        Rises (fun z => F ((x,r),z)) c u ↔ Rises (fun z => F ((x,r),z)) c v) →
      ∃ c : ℝ, |c| ≤ K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ I r, ∀ v ∈ I r,
        |F ((x,r),u)-F ((x,r),v)-c*(u-v)| ≤ r^(δ:ℝ)*|u-v| := by
  have hs := slopes_rel (I := fun p => I p.2) hf
    (hi.comp ((Func.snd.comp Func.fst).prod Func.snd))
  obtain ⟨p,hp,hp'⟩ := convergence hs.inf
  obtain ⟨q,hq,hq'⟩ := convergence hs.sup
  refine ⟨min p q,lt_min hp hq,?_⟩
  intro x hg he
  obtain ⟨c,hc,hl,hu⟩ := slope_limit hk hn hg (known_fibre hs.inf x) (known_fibre hs.sup x) he
  refine ⟨c,hc,?_⟩
  filter_upwards [hg,hn,hp' x c hl,hq' x c hu,Ioo_mem_nhdsGT one_pos] with r hg hn hl hu hr
  obtain ⟨a,b,hab,hI⟩ := hn
  rw [hI] at hg hl hu ⊢
  apply secant_bound_of_extrema hg hab
  · exact hl.trans (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (Rat.cast_mono (min_le_left ..)))
  exact hu.trans (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (Rat.cast_mono (min_le_right ..)))

end Tame
end STLC3
