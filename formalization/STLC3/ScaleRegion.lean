/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

variable {M₁ M₂ g₀ : Space → ℝ} {ψ : Space → Space} {Y₂ : ℝ × ℝ}
namespace Scale

lemma radius_factor (k : ℕ) (ht : 0 < t) (ha : 0 ≤ a) (z : ℝ) :
    radius k (t,a,z) = root (k+1) t * factor k (a/t) := by
  have hh : 0 < t+a := by positivity
  have he : 0 < 1+a/t := by positivity
  simp only [radius,factor,abs_of_pos hh]
  rw [show t+a = t*(1+a/t) from by rw [mul_add,mul_one,mul_div_cancel₀ _ ht.ne']]
  exact Real.mul_rpow ht.le he.le

lemma enter_scaled (k : ℕ) (ht : 0 < t) (ha : 0 ≤ a) (z : ℝ) :
    enter k (t,a,z) = scaled k (root (k+1) t,a/t,z/t) := by
  have hr := root_pos (k+1) ht
  have hp := root_pow (Nat.succ_pos k) ht.le
  rw [pow_succ] at hp
  have hf := factor_pos k (div_nonneg ha ht.le)
  simp only [enter,scaled,radius_factor k ht ha,mul_pow]
  congr 2
  · field_simp
    exact hp.symm
  field_simp
  linarith only [congrArg (fun r => z*r) hp]

lemma uniform {P : Space → Prop} (C : ℝ)
    (h : ∀ y ∈ rectangle C, ∀ᶠ p in 𝓝 ((0:ℝ),y), P p) (k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 (2*t), ∀ z : ℝ, |z| ≤ C*t →
      P (root (k+1) t,a/t,z/t) := by
  have ht := (root_near (Nat.succ_pos k)).mono_right nhdsWithin_le_nhds
  filter_upwards [ht.eventually (tube (compact_rectangle C) h),self_mem_nhdsWithin]
    with t hh ht a ha z hz
  exact hh (a/t,z/t) ⟨normalize_axis ht ha,normalize_height ht hz⟩

lemma enter_small {P : Space → Prop} (C : ℝ) (k : ℕ) (hp : ∀ᶠ p in 𝓝 (0:Space), P p) :
    OnStrip C (fun w => P (enter k w)) := by
  have h (y : ℝ × ℝ) (hy : y ∈ rectangle C) :
      ∀ᶠ p in 𝓝 ((0:ℝ),y), P (scaled k p) := by
    have ht := (scaled_regular k y hy.1.1).continuousAt.tendsto
    rw [scaled_zero] at ht
    exact ht.eventually hp
  unfold OnStrip
  filter_upwards [uniform (P := fun p => P (scaled k p)) C h k,self_mem_nhdsWithin]
    with t hh ht a ha z hz
  rw [enter_scaled k ht ha.1 z]
  exact hh a ha z hz

def unpack (k : ℕ) (w : Space) : Space := (w.1,(w.1^k)⁻¹ • w.2)

lemma unpack_pack (k : ℕ) (hp : 0 < w.1) : unpack k (pack k w) = w :=
  Prod.ext rfl (inv_smul_smul₀ (pow_ne_zero k hp.ne') w.2)

lemma pack_unpack (k : ℕ) (hp : 0 < w.1) : pack k (unpack k w) = w :=
  Prod.ext rfl (smul_inv_smul₀ (pow_ne_zero k hp.ne') w.2)

lemma unpack_regular (k : ℕ) (hp : 0 < w.1) : AnalyticAt ℝ (unpack k) w :=
  (analytic_fst w).prod (((analytic_fst w).fun_pow k).fun_inv
    (pow_ne_zero k hp.ne') |>.fun_smul (analytic_snd w))

end Scale
end Twin
end MonotoneChart
end STLC3
