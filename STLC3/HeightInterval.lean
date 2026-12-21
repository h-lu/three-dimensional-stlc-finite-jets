/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UpperPrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {ε : ℝ} {l : ℝ → ℝ}

/-- A single constant coefficient is used at both radii. -/
def Between (f g l : ℝ → ℝ) := ∃ θ ∈ Icc (0:ℝ) 1, ∀ p, l p = f p + θ*(g p-f p)

lemma Between.left (f g : ℝ → ℝ) : Between f g f :=
  ⟨0,left_mem_Icc.mpr zero_le_one,by simp⟩
lemma Between.right (f g : ℝ → ℝ) : Between f g g :=
  ⟨1,right_mem_Icc.mpr zero_le_one,by simp⟩

lemma Between.flip (hl : Between f g l) :
    Between (fun x => -g x) (fun x => -f x) (fun x => -l x) := by
  obtain ⟨θ,hθ,he⟩ := hl
  exact ⟨1-θ,⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩,fun p => by dsimp only; rw [he]; ring⟩

lemma Between.bound (hl : Between f g l) (hf : |f p| ≤ r) (hg : |g p| ≤ r) : |l p| ≤ r := by
  obtain ⟨θ,hθ,he⟩ := hl
  rw [he,show f p + θ*(g p-f p) = (1-θ)*f p + θ*g p by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hθ.1,abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hθ.2),
    mul_le_mul_of_nonneg_left hg hθ.1]

lemma Between.zero (hl : Between f g l) (hf : Puiseux f) (hg : Puiseux g) : l 0 = 0 := by
  obtain ⟨θ,hθ,he⟩ := hl
  simp [he,hf.zero,hg.zero]

lemma Between.diff (hl : Between f g l) :
    ∃ θ ∈ Icc (0:ℝ) 1, ∀ p, g p-l p = θ*(g p-f p) := by
  obtain ⟨θ,hθ,he⟩ := hl
  exact ⟨1-θ,⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩,fun p => by rw [he]; ring⟩

/-- Uniform domination by the upper endpoint for outward tests, if
the relative time allowance is small. -/
theorem Valid.interval (ha : A.Valid X) (hf : Puiseux f) (hg : Puiseux g)
    (hfg : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < g s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ q ∈ Ioo 0 ε, ∀ d ∈ Ioc (0:ℝ) 1, ∀ l,
      Between f g l → A.outward l ε q d ≤ A.outward g ε q d := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  obtain ⟨a,h₀,he⟩ := (hg.sub hf).relative (hfg.mono fun _ he => sub_pos.mpr he)
  obtain ⟨η,hη,h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and hfg)
  filter_upwards [Ioo_mem_nhdsGT h.radius,Ioo_mem_nhdsGT hη,h.small_slope (half_pos h₀),
    small_height hf h.radius,small_height hg h.radius] with ε hε hη hc h₁' h₂' q hq d hd l hl
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2⟩
  have hp := inner_mem hq.1 hd'
  have hp' : (1-d)*q ∈ Icc 0 ε := ⟨hp.1,hp.2.trans hq.2.le⟩
  have hq' : q ∈ Icc 0 ε := ⟨hq.1.le,hq.2.le⟩
  obtain ⟨hh,hh'⟩ := h₁ ⟨hq.1,hq.2.trans hη.2⟩
  obtain ⟨hu,hv⟩ := hh d hd'
  have hs : 2*A.slopeCost C*ε*d*(g q - f q) ≤ a*d*(g q-f q) := by
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hh'.le)
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) hd.1.le
  have hz := mul_nonneg (mul_nonneg h₀.le hd.1.le) (sub_nonneg.mpr hh'.le)
  apply h.raise ⟨hε.1,hε.2.le⟩ hq hd (hl.bound (h₁' _ hp') (h₂' _ hp'))
    (hl.bound (h₁' _ hq') (h₂' _ hq')) (h₂' _ hp') (h₂' _ hq')
  all_goals obtain ⟨θ,hθ,hθ'⟩ := hl.diff
  · rw [hθ']; exact mul_nonneg hθ.1 hu
  · rw [hθ',hθ']; exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hz.trans hv)) hθ.1
  rw [hθ',hθ']
  linarith only [mul_le_mul_of_nonneg_left (hs.trans hv) hθ.1]

def Blocked (A : Study) (f g : ℝ → ℝ) (ε : ℝ) :=
  ∀ q ∈ Ioo 0 ε, ∀ d ∈ Ioc (0:ℝ) 1, ∀ l, Between f g l → A.outward l ε q d ≤ 0

theorem blocked (ha : A.Valid X) (hf : Puiseux f) (hg : Puiseux g)
    (hfg : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < g s) (hu : ¬A.Upper g) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A.Blocked f g ε := by
  rw [Upper,not_frequently] at hu
  filter_upwards [hu,ha.interval hf hg hfg] with ε hε hi q hq d hd l hl
  exact (hi q hq d hd l hl).trans (le_of_not_gt fun hh => hε ⟨q,hq,d,hd,hh⟩)

lemma single_blocked (hu : ¬A.Upper f) : ∀ᶠ ε in 𝓝[>] (0:ℝ), A.Blocked f f ε := by
  rw [Upper,not_frequently] at hu
  filter_upwards [hu] with ε hε q hq d hd l hl
  obtain ⟨_,_,he⟩ := hl
  have hh : l = f := funext fun x => by simpa using he x
  rw [hh]
  exact le_of_not_gt fun hh => hε ⟨q,hq,d,hd,hh⟩

end Study
end System
end STLC3
