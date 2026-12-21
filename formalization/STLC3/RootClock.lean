/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinSection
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

open Scale

def clock (k : ℕ) (M t : ℝ) := M * root (k+1) t

lemma clock_small (k : ℕ) (M : ℝ) : Tendsto (clock k M) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mul_zero] using! ((root_near (Nat.succ_pos k)).mono_right
    nhdsWithin_le_nhds).const_mul M

lemma clock_pos (k : ℕ) (h : 0 < M) (ht : 0 < t) : 0 < clock k M t :=
  mul_pos h (root_pos _ ht)

lemma clock_deriv (k : ℕ) (M : ℝ) (ht : 0 < t) :
    HasDerivAt (clock k M) (M / (((k:ℝ)+1)*root (k+1) t^k)) t := by
  have ha : AnalyticAt ℝ (root (k+1)) t := real_power_analytic ht _
  have hd := ha.differentiableAt.hasDerivAt.pow (k+1)
  have he : (RayHeight.root (k+1))^(k+1) =ᶠ[𝓝 t] id := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact root_pow (Nat.succ_pos k) (le_of_lt hy)
  have hu := hd.unique ((hasDerivAt_id t).congr_of_eventuallyEq he)
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hu
  have hp := root_pos (k+1) ht
  have hz : deriv (root (k+1)) t = 1 / (((k:ℝ)+1)*root (k+1) t^k) := by
    rw [eq_div_iff (by positivity),mul_comm]
    exact hu
  simpa only [hz,mul_one_div] using! ha.differentiableAt.hasDerivAt.const_mul M

lemma clock_bound (ht : 0 < t) (hM : 0 < M)
    (h : ((k:ℝ)+1)*root (k+1) t^k ≤ u*M) :
    0 < u ∧ t ≤ u * clock k M t ∧
    ∃ d : ℝ, HasDerivAt (clock k M) d t ∧ 1 ≤ d*u := by
  have hp := root_pos (k+1) ht
  have hh : 0 < ((k:ℝ)+1)*root (k+1) t^k := by positivity
  refine ⟨pos_of_mul_pos_left (hh.trans_le h) hM.le,?_,_,clock_deriv k M ht,?_⟩
  · have hf := (le_mul_of_one_le_left (pow_nonneg hp.le k)
      (by simp : (1:ℝ) ≤ (k:ℝ)+1)).trans h
    have he := mul_le_mul_of_nonneg_right hf hp.le
    rwa [← pow_succ,root_pow (Nat.succ_pos k) ht.le,mul_assoc] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hh,one_mul,mul_comm M]
  exact h

lemma power_floor (k : ℕ) (ht : 0 < t) (ha : 0 ≤ a) (hx : 0 < s) (hg : 0 < e)
    (he : t+a = (s*e)^(k+1)) (hv : ((k:ℝ)+1)*e^k ≤ u*M) :
    ((k:ℝ)+1)*root (k+1) t^k ≤ s^k*u*M := by
  have hr : root (k+1) t ≤ s*e := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) (mul_pos hx hg).le
    rw [root_pow (Nat.succ_pos k) ht.le,← he]
    exact le_add_of_nonneg_right ha
  have hu := pow_le_pow_left₀ (root_pos _ ht).le hr k
  rw [mul_pow] at hu
  calc
    _ ≤ ((k:ℝ)+1)*(s^k*e^k) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = s^k * (((k:ℝ)+1)*e^k) := mul_left_comm _ _ _
    _ ≤ s^k*u*M := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by positivity)

end Twin
end MonotoneChart
end STLC3
