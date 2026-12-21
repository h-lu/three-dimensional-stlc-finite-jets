/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteGerm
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

/-- After writing the unknown height as t times a bounded variable,
the slope is uniformly Lipschitz in that variable. Outside the strip
the function is to be extended by clipping at the endpoints. -/
structure Law (A : ℝ × ℝ → ℝ) : Prop where
  tame : Func A
  bound : ∃ K : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, |A (s,x)| ≤ K
  lip : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x y, |A (s,x)-A (s,y)| ≤ |x-y|/4

def defect (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  f s + radial f s - A (s,f s)

lemma finite_cases (hf : one.known f) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), f s = 0) ∨ ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≠ 0 := by
  rcases one.sign hf with h|h|h
  · exact .inl h
  · exact .inr (h.mono fun _ he => he.ne)
  exact .inr (h.mono fun _ he => he.ne')

lemma radial_subtract (hf : FiniteGerm f) (hg : FiniteGerm g) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial (fun t => f t-g t) s = radial f s-radial g s := by
  filter_upwards [regular.scalar hf.known,regular.scalar hg.known] with s hs ht
  change radial (f-g) s = _
  rw [radial,(hs.differentiableAt.hasDerivAt.sub ht.differentiableAt.hasDerivAt).deriv,
    smul_sub]
  rfl

namespace Law
variable (H : Law A)
include H

lemma eval (hf : FiniteGerm f) : FiniteGerm (fun s => A (s,f s)) := by
  obtain ⟨K,hK⟩ := H.bound
  exact FiniteGerm.of_bound (H.tame one (regular.point.prod (one.tuple_scalar hf.known))).scalar
    (hK.mono fun _ hs => hs _)

lemma residual (hf : FiniteGerm f) : FiniteGerm (defect A f) :=
  (hf.add hf.euler.1).sub (H.eval hf)

lemma ordered (hf : FiniteGerm f) (hg : FiniteGerm g)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), g s < f s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s-g s ≤ 2*(defect A f s-defect A g s) := by
  obtain ⟨b,hb,ht⟩ := (hf.sub hg).log_derivative
    (h.mono fun _ he => (sub_pos.mpr he).ne')
  filter_upwards [ht.eventually_const_le (by linarith : -(1:ℝ)/4 < b),h,
    radial_subtract hf hg,H.lip] with s hs hp he hl
  rw [he,le_div_iff₀ (sub_pos.mpr hp)] at hs
  have hm := hl (f s) (g s)
  rw [abs_of_pos (sub_pos.mpr hp)] at hm
  rw [defect,defect]
  linarith only [hs,(le_abs_self _).trans hm]

/-- The scalar equation is strictly monotone on bounded Puiseux germs.
A small residual therefore pins down the position in a narrow strip. -/
lemma compare (hf : FiniteGerm f) (hg : FiniteGerm g) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), |f s-g s| ≤ 2 * |defect A f s - defect A g s| := by
  rcases one.compare hf.known hg.known with h|h|h
  · filter_upwards [h] with s hs
    rw [hs,sub_self,abs_zero]
    positivity
  · filter_upwards [H.ordered hg hf h,h] with s hs ht
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht),abs_sub_comm (defect A f s)]
    exact hs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  filter_upwards [H.ordered hf hg h,h] with s hs ht
  rw [abs_of_pos (sub_pos.mpr ht)]
  exact hs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

lemma unique (hf : FiniteGerm f) (hg : FiniteGerm g)
    (hf' : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s = 0)
    (hg' : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A g s = 0) : f =ᶠ[𝓝[>] 0] g := by
  filter_upwards [H.compare hf hg,hf',hg'] with s hs he hu
  exact sub_eq_zero.mp (by simpa [he,hu] using hs)

end Law
end Singular
end STLC3
