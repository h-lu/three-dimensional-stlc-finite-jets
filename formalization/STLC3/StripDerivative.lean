/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransitChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

def kick (n : ℕ) (y : ℝ) := y^(n+4)
def precision (n : ℕ) := 2*n+5

lemma normal_error {u v B C h R : ℝ}
    (hs : |b| ≤ 1) (hy : |u - B*h| ≤ R) (hz : |v - C*h| ≤ R)
    (hf : |x-b*u| ≤ R) (he : |v-x| ≤ R) : |C-b*B| * |h| ≤ 4*R := by
  have h₁ : |b*(u-B*h)| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hy
  rw [← abs_mul]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp hz).2,
    (abs_le.mp hf).1,(abs_le.mp he).1],by linarith only [(abs_le.mp h₁).2,
    (abs_le.mp hz).1,(abs_le.mp hf).2,(abs_le.mp he).2]⟩

lemma kick_bound (n : ℕ) (C : ℝ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), C*|kick n y| ≤ y^(n+3) ∧
      C*(kick n y)^2 ≤ y^(precision n) ∧
      4*y^(precision n) ≤ y^n*|kick n y| := by
  filter_upwards [Ioo_mem_nhdsGT one_pos,cost_power (n+3) C,
    cost_power (2*n+7) C,cost_power (2*n+4) 4] with y hy h₁ h₂ h₃
  rw [kick,abs_of_pos (pow_pos hy.1 _),← pow_mul,← pow_add]
  rw [show (n+4)*2 = 2*n+7+1 by omega,show n+(n+4) = 2*n+4 by omega]
  exact ⟨h₁,h₂.trans (pow_le_pow_of_le_one hy.1.le hy.2.le (by unfold precision; omega)),h₃⟩

lemma Flat.kick_taylor (hf : Flat f) (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u| ≤ y^(n+3) →
      |f (y+u)-f y-deriv f y*u| ≤ y^(precision n) := by
  filter_upwards [hf.taylor.uniform (n+1) one_pos,self_mem_nhdsWithin] with y ht hy u hu
  apply le_of_mul_le_mul_left _ (show 0 < y from hy)
  apply (ht u (by rwa [one_mul])).trans
  rw [← sq_abs,mul_comm y,← pow_succ,show precision n+1=(n+3)*2 by unfold precision; omega,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hu 2

namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)

def tap (θ : ℝ) (f : ℝ → ℝ) (n : ℕ) (y x : ℝ) :=
  W.flow (D.line θ f y x,kick n y)

lemma grid_tends (hf : Flat f) (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y => ((y,f y),g y)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  ((show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds).prodMk_nhds hf.curve.limit).prodMk_nhds hx

lemma line_tends (θ : ℝ) (hf : Flat f) (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y => D.line θ f y (g y)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  (D.surface_limit θ).comp (grid_tends hf hx)

lemma kick_tends (n : ℕ) : Tendsto (kick n) (𝓝[>] 0) (𝓝 0) :=
  (powers (d := n+4) (by omega)).mono_right nhdsWithin_le_nhds

lemma tap_tends (θ : ℝ) (hf : Flat f) (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) (n : ℕ) :
    Tendsto (fun y => D.tap W θ f n y (g y)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  W.tends.comp ((D.line_tends θ hf hx).prodMk_nhds (kick_tends n))

lemma trace_estimate (θ : ℝ) (hf : Flat f) (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) (n : ℕ) (B : Axis) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      let u := B (D.foot (D.tap W θ f n y (g y))) - B (seat F a θ (y,f y))
      |u| ≤ y^(n+3) ∧ |u - B (D.projected W (seat F a θ (y,f y),g y)) * kick n y| ≤
        y^(precision n) := by
  obtain ⟨C,_,he⟩ := D.trace_bound W θ B
  filter_upwards [((grid_tends hf hx).prodMk_nhds (kick_tends n)).eventually he,
    kick_bound n C] with y h hb
  exact ⟨h.1.trans hb.1,h.2.trans hb.2.1⟩

theorem tap_derivative (θ : ℝ) (hf : Flat f) (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      let p := D.tap W θ f n y (g y)
      |D.baseY θ p - y| ≤ y^(n+3) ∧
      (|D.baseZ p - f (D.baseY θ p)| ≤ y^(precision n) →
        |D.crossingError W θ f y (g y)| ≤ y^n) := by
  have ht := hf.slope.abs
  rw [abs_zero] at ht
  filter_upwards [D.trace_estimate W θ hf hx n (ordinate F θ),
    D.trace_estimate W θ hf hx n F.Z,ht.eventually_le_const one_pos,
    hf.kick_taylor n,kick_bound n 1,self_mem_nhdsWithin] with y he hz hs hf hk hy
  simp only [seat_Z,seat_Y] at he hz
  refine ⟨he.1,?_⟩
  intro hh
  let p := D.tap W θ f n y (g y)
  have hp := hf (D.baseY θ p-y) he.1
  rw [add_sub_cancel] at hp
  have he' : |D.baseZ p - f y - (f (D.baseY θ p)-f y)| ≤ y^(precision n) := by
    rwa [sub_sub_sub_cancel_right]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (pow_pos (show 0 < y from hy) (n+4)).ne')
  exact (normal_error hs he.2 hz.2 hp he').trans hk.2.2

end Transit

end Cut
end System
end STLC3
