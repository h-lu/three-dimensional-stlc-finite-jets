/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ContactSecant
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

lemma power_mono (H : ContactSequence A) (hl : l ≤ n) (hq : q ∈ Ioc (0:ℝ) 1) :
    q^(H.k n:ℝ) ≤ q^(H.k l:ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2 (Rat.cast_mono (H.strict.monotone hl))

lemma Q_tail (H : ContactSequence A) (hl : l ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ q ∈ Ioc (0:ℝ) 1, ∀ d ∈ Ioc (0:ℝ) 1,
      |H.Q n q d-H.Q l q d| ≤ K*q^(H.k l:ℝ) := by
  induction n,hl using Nat.le_induction with
  | base =>
    refine ⟨1,one_pos,?_⟩
    intro q hq d _
    simpa using (Real.rpow_pos_of_pos hq.1 (H.k l:ℝ)).le
  | succ n hn ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨K,hK,he⟩ := psi_bound (H.gt n).le
    refine ⟨C+K*|H.c n|,by positivity,?_⟩
    intro q hq d hd
    rw [Q_step,add_sub_right_comm,add_mul]
    apply (abs_add_le ..).trans
    apply add_le_add (h q hq d hd)
    rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hq.1 _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (he d hd) (abs_nonneg _))
      (H.power_mono hn hq) (Real.rpow_pos_of_pos hq.1 _).le (by positivity)

lemma Q_local (H : ContactSequence A) (hl : l ≤ n) (d : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ u in 𝓝 d, ∀ q ∈ Ioc (0:ℝ) 1,
      |(H.Q n q u-H.Q l q u)-(H.Q n q d-H.Q l q d)| ≤ K*|u-d| * q^(H.k l:ℝ) := by
  induction n,hl using Nat.le_induction with
  | base =>
    refine ⟨1,one_pos,Eventually.of_forall ?_⟩
    intro u q hq
    simp only [sub_self,abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos hq.1 _).le
  | succ n hn ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨K,hK,he⟩ := psi_local (H.gt n).le d
    refine ⟨C+K*|H.c n|,by positivity,?_⟩
    filter_upwards [h,he] with u hu hu' q hq
    rw [Q_step,Q_step,show H.Q n q u + psi (H.k n) u * H.c n*q^(H.k n:ℝ) - H.Q l q u -
      (H.Q n q d + psi (H.k n) d * H.c n*q^(H.k n:ℝ) - H.Q l q d) =
      (H.Q n q u-H.Q l q u)-(H.Q n q d-H.Q l q d) +
        (psi (H.k n) u-psi (H.k n) d)*H.c n*q^(H.k n:ℝ) by ring,
        add_mul,add_mul, mul_right_comm K]
    apply (abs_add_le ..).trans
    apply add_le_add (hu q hq)
    rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hq.1 _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hu' (abs_nonneg _))
      (H.power_mono hn hq) (Real.rpow_pos_of_pos hq.1 _).le (by positivity)


lemma P_tail (H : ContactSequence A) (hl : l ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ q ∈ Ioc (0:ℝ) 1, |H.P n q-H.P l q| ≤ K*q^(H.k l:ℝ) := by
  obtain ⟨K,hK,he⟩ := H.Q_tail hl
  have hh (n : ℕ) (q : ℝ) (hq : 0 ≤ q) : H.Q n q 1 = H.P n q := by
    simpa only [mul_one,sub_self,zero_mul,(H.puiseux n).zero,sub_zero] using
      H.Q_mul n hq (right_mem_Ioc.mpr one_pos)
  refine ⟨K,hK,?_⟩
  intro q hq
  simpa only [hh n q hq.1.le,hh l q hq.1.le] using he q hq 1 (right_mem_Ioc.mpr one_pos)

theorem Q_moving (H : ContactSequence A) (hl : l ≤ n) (d : ℝ) {δ : ℚ} (hδ : 0 < δ)
    (hj : j < H.k l + δ) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ u, |u-d| ≤ q^(δ:ℝ) →
      |(H.Q n q u-H.Q l q u)-(H.Q n q d-H.Q l q d)| ≤ q^(j:ℝ) := by
  obtain ⟨C,hC,h⟩ := H.Q_local hl d
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff_ball.mp h
  have ht := power_zero (by exact_mod_cast hδ : (0:ℝ) < δ)
  have hj' : (j:ℝ) < H.k l + (δ:ℝ) := by exact_mod_cast hj
  filter_upwards [Ioo_mem_nhdsGT one_pos,ht.eventually_lt_const hη,power_lt hj' C]
    with q hq he hb u hu
  have hh := hη' u (by rw [mem_ball,Real.dist_eq]; exact hu.trans_lt he) q ⟨hq.1,hq.2.le⟩
  rw [Real.rpow_add hq.1,mul_comm (q^(H.k l:ℝ)),← mul_assoc] at hb
  exact hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hC.le)
    (Real.rpow_pos_of_pos hq.1 _).le).trans hb.le)

end ContactSequence

end Study
end System
end STLC3
