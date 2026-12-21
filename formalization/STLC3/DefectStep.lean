/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

def adjusted (A : ℝ × ℝ → ℝ) (f g : ℝ → ℝ) (s : ℝ) :=
  f s + defect A f s * g s

def rate (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  radial (defect A f) s / defect A f s

def correction (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (s y : ℝ) :=
  variation A f (defect A f) s y - 1 - (1+rate A f s)*y

def NoRoot (A : ℝ × ℝ → ℝ) :=
  ∀ ⦃f⦄, FiniteGerm f → ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0

namespace Law
variable (H : Law A)
include H

lemma choose_rate (hf : FiniteGerm f) (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (rate A f) (𝓝[>] 0) (𝓝 b) :=
  (H.residual hf).log_derivative hn

lemma rate_finite (hf : FiniteGerm f) (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0) :
    FiniteGerm (rate A f) := by
  obtain ⟨b,_,ht⟩ := H.choose_rate hf hn
  have hr := H.residual hf
  exact ⟨one.div hr.euler.1.known hr.known,b,ht⟩

lemma root_coefficient (hf : FiniteGerm f) (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0) :
    ∃ y : ℝ, y ∈ Ico (-2) 0 ∧ Tendsto (fun s => correction A f s y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,hb,ht⟩ := H.choose_rate hf hn
  obtain ⟨L,hL,h₀,hl⟩ := H.variation_limit hf (H.residual hf)
  obtain ⟨y,hy,he⟩ := coefficient hb h₀ hl
  have h := ((hL y).sub_const 1).sub ((ht.const_add 1).mul_const y)
  rw [show L y - 1 - (1+b)*y = 0 by linarith] at h
  exact ⟨y,hy,h⟩

lemma adjusted_defect (hf : FiniteGerm f) (hg : FiniteGerm g)
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), defect A (adjusted A f g) s / defect A f s =
      radial g s - correction A f s (g s) := by
  filter_upwards [regular.scalar hf.known,regular.scalar hg.known,
    regular.scalar (H.residual hf).known,hn] with s hs ht hr hp
  have hd : HasDerivAt (adjusted A f g)
      (deriv f s + (deriv (defect A f) s * g s + defect A f s * deriv g s)) s :=
    hs.differentiableAt.hasDerivAt.add
      (hr.differentiableAt.hasDerivAt.mul ht.differentiableAt.hasDerivAt)
  have he : defect A f s = f s + s * deriv f s - A (s,f s) := rfl
  rw [defect,radial,hd.deriv,adjusted,radial,correction,variation,rate,radial]
  simp only [smul_eq_mul]
  field_simp
  linarith only [he]

/-- For each nonzero residual there is a nearby bounded germ with a
residual of strictly smaller order of magnitude. -/
theorem improve (hf : FiniteGerm f) (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0) :
    ∃ y : ℝ, y ∈ Ico (-2) 0 ∧
      Tendsto (fun s => defect A (shift A f y) s / defect A f s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨y,hy,he⟩ := H.root_coefficient hf hn
  refine ⟨y,hy,?_⟩
  have ht := (FiniteGerm.const y).euler.2.sub he
  rw [sub_zero] at ht
  exact ht.congr' (EventuallyEq.symm (H.adjusted_defect hf (FiniteGerm.const y) hn))

end Law
end Singular
end STLC3
