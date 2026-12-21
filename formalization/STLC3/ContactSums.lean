/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripLinear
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n d : ℕ} {c : ℝ}

def sum (H : ContactSequence A) (v : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  ∑ i ∈ Finset.range n, v i * H.c i * r^(H.k i:ℝ)

variable (H) (v : ℕ → ℝ)

lemma sum_succ (n : ℕ) (r : ℝ) :
    H.sum v (n+1) r = H.sum v n r + v n*H.c n*r^(H.k n:ℝ) :=
  Finset.sum_range_succ _ n

lemma sum_one (n : ℕ) : H.sum (fun _ => 1) n = H.P n := by
  induction n with
  | zero => rw [H.start]; ext; simp [sum]
  | succ n ih => ext; rw [sum_succ,H.step,ih,one_mul,shift]

lemma sum_lead (hin : i < n) :
    Tendsto (fun r => (H.sum v n r-H.sum v i r)/r^(H.k i:ℝ)) (𝓝[>] (0:ℝ))
      (𝓝 (v i*H.c i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · have hh := sub_pos.mpr (show (H.k i:ℝ) < H.k n by exact_mod_cast H.strict h)
      have ht := (ih h).add ((power_zero hh).const_mul (v n*H.c n))
      rw [mul_zero,add_zero] at ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [sum_succ,add_sub_right_comm,add_div,Real.rpow_sub hr,← mul_div_assoc]
    have he : n = i := by omega
    subst n
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [sum_succ,add_sub_cancel_left,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne']

lemma lead (hin : i < n) :
    Tendsto (fun r => (H.P n r-H.P i r)/r^(H.k i:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (H.c i)) := by
  simpa only [sum_one,one_mul] using H.sum_lead (fun _ => 1) hin

lemma scaled (hin : i ≤ n) (hi : j < H.k i) :
    Tendsto (fun r => (H.P n r-H.P i r)/r^(j:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rcases hin.eq_or_lt with rfl|hin
  · simp
  exact lower_exponent (H.lead hin) (by exact_mod_cast hi)

lemma near_strip (hin : i+1 ≤ n) : ∀ᶠ r in 𝓝[>] (0:ℝ), H.P n r ∈ H.strip i r := by
  have ht := (H.scaled hin (H.mid_lt i)).abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos,self_mem_nhdsWithin] with r hr h₀
  rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos h₀ _),div_le_iff₀ (Real.rpow_pos_of_pos h₀ _),
    one_mul] at hr
  exact mem_strip.mpr hr

lemma sum_grid (hd : 0 < d) (hh : ∀ j, j < n → Lattice d (H.k j)) : OnGrid d (H.sum v n) := by
  induction n with
  | zero => simpa only [show H.sum v 0 = fun _ => 0 by ext; simp [sum]] using OnGrid.zero d
  | succ n ih =>
    rw [show H.sum v (n+1) = _ from funext (H.sum_succ v n)]
    exact (ih (fun i hi => hh i (Nat.lt_succ_of_lt hi))).add
      ((OnGrid.power hd (hh n (Nat.lt_succ_self n))).mul_const _)


end ContactSequence

end Study
end System
end STLC3
