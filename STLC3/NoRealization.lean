/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnboundedContact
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
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

/-- Agreement to each prescribed precision on an unbounded set of
truncations. No regularity away from the positive half-line is used. -/
def Realizes (H : ContactSequence A) (f : ℝ → ℝ) :=
  ∀ k : ℕ, ∃ᶠ i in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), |H.P i r - f r| ≤ r^k

lemma Realizes.limit (h : H.Realizes f) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨i,hi⟩ := (h 1).exists
  have ht := (H.puiseux i).limit.abs.add
    (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_id'.mpr nhdsWithin_le_nhds)
  rw [abs_zero,add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hi] with r hr
  rw [pow_one,abs_sub_comm] at hr
  rw [← Real.norm_eq_abs] at hr
  exact (norm_le_norm_sub_add (f r) (H.P i r)).trans (by
    rw [add_comm,Real.norm_eq_abs (H.P i r)]
    exact add_le_add le_rfl hr)

lemma near_shift {k : ℕ} (H : ContactSequence A) (a : ℝ) (hk : (k:ℝ) < H.k n)
    (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), |H.P n r-f r| ≤ r^(k+1:ℕ)) :
    Near f (shift (H.P n) (H.k n) a) k := by
  filter_upwards [hh,power_lt hk (2*|a|),Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)]
    with r hr he h₀
  rw [Real.rpow_natCast] at he
  rw [pow_succ] at hr
  rw [shift,add_sub_right_comm]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos h₀.1 _)]
  linarith only [he,hr,mul_le_mul_of_nonneg_left h₀.2.le (pow_nonneg h₀.1.le k)]

theorem no_puiseux (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hf : Puiseux f) : ¬ H.Realizes f := by
  intro h
  by_cases hu : A.Upper f
  · obtain ⟨k,_,he⟩ := hu.precision ha hf
    obtain ⟨i,hi,hk⟩ := ((h (k+1)).and_eventually
      ((H.grows ha hc).eventually (eventually_gt_atTop (k:ℝ)))).exists
    exact (hc.rev (H.puiseuxD i)).mp (H.lower i)
      (he _ (H.puiseuxD i) (H.near_shift _ hk hi))
  obtain ⟨k,_,he⟩ := ((hc.rev hf).mpr hu).precision ha hf
  obtain ⟨i,hi,hk⟩ := ((h (k+1)).and_eventually
    ((H.grows ha hc).eventually (eventually_gt_atTop (k:ℝ)))).exists
  exact (hc _ (H.puiseuxU i)).mp (H.upper i)
    (he _ (H.puiseuxU i) (H.near_shift _ hk hi))

theorem no_known (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hf : one.known f) : ¬ H.Realizes f := by
  intro h
  let g := fun r => if r = 0 then 0 else f r
  have he : f =ᶠ[𝓝[>] 0] g :=
    eventually_mem_nhdsWithin.mono fun _ hp => (ite_eq_right (show (0:ℝ) < _ from hp).ne').symm
  apply H.no_puiseux ha hc (Puiseux.of_known (one.congr hf he) (h.limit.congr' he) (by simp [g]))
  intro k
  exact (h k).mono fun _ hi => (hi.and he).mono fun r hh => by rw [← hh.2]; exact hh.1

end ContactSequence

end Study
end System
end STLC3
