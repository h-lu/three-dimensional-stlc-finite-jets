/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RecoverSlope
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


lemma Near.symm {n : ℕ} (h : Near f g n) : Near g f n :=
  h.mono fun _ hh => by rwa [abs_sub_comm]

lemma Near.drop {l n : ℕ} (h : Near f g n) (hn : l ≤ n) : Near f g l := by
  filter_upwards [h,Ioo_mem_nhdsGT one_pos] with r hr hp
  exact hr.trans (pow_le_pow_of_le_one hp.1.le hp.2.le hn)

lemma Near.trans {n : ℕ} {u : ℝ → ℝ} (h : Near f g (n+1)) (h' : Near g u (n+1)) :
    Near f u n := by
  filter_upwards [h,h',Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with r hr hr' hp
  rw [pow_succ] at hr hr'
  exact (abs_sub_le _ (g r) _).trans (by
    linarith only [hr,hr',mul_le_mul_of_nonneg_left hp.2.le (pow_nonneg hp.1.le n)])

open Tame.Radius
namespace ContactSequence
variable {H : ContactSequence A} {i l n N : ℕ}

/-- Agreement with the common tail, at one prescribed precision. -/
def Agrees (H : ContactSequence A) (f : ℝ → ℝ) (n : ℕ) :=
  ∀ᶠ i in atTop, Near f (H.P i) n

lemma Agrees.drop (h : H.Agrees f n) (hl : l ≤ n) : H.Agrees f l :=
  h.mono fun _ hi => hi.drop hl

lemma Agrees.trans (h : H.Agrees f (n+1)) (hg : Near f g (n+1)) : H.Agrees g n :=
  h.mono fun _ hi => hg.symm.trans hi

lemma Agrees.near (h : H.Agrees f (n+1)) (hg : H.Agrees g (n+1)) : Near f g n := by
  obtain ⟨_,hi,hi'⟩ := (h.and hg).exists
  exact hi.trans hi'.symm

lemma Agrees.limit (h : H.Agrees f 1) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨i,hi⟩ := h.exists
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

lemma agrees_of_order (H : ContactSequence A) (hi : (n:ℝ) < H.k i) :
    H.Agrees (H.P i) n := by
  filter_upwards [eventually_ge_atTop i] with l hl
  obtain ⟨K,_,he⟩ := H.P_tail hl
  filter_upwards [power_lt hi K,Ioo_mem_nhdsGT one_pos] with r hr h₀
  rw [Real.rpow_natCast] at hr
  exact (he _ ⟨h₀.1,h₀.2.le⟩).trans hr.le

lemma Agrees.inside (h : H.Agrees f N) (hn : (H.mid n:ℝ) < N) :
    H.Inside n f N := by
  obtain ⟨i,hf,hi⟩ := (h.and (eventually_gt_atTop n)).exists
  obtain ⟨K,_,he⟩ := H.P_tail hi
  have h₁ : (H.mid n:ℝ) < H.k (n+1) := by exact_mod_cast H.mid_lt n
  filter_upwards [hf,power_lt hn 6,power_lt h₁ (2*K),Ioo_mem_nhdsGT one_pos]
    with r hf hp hq hr w hw
  rw [Real.rpow_natCast] at hp
  rw [abs_sub_comm] at hf
  apply mem_strip.mpr
  rw [add_sub_right_comm]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (pow_pos hr.1 _)]
  apply (add_le_add_left (abs_sub_le _ (H.P i r) _) _).trans
  linarith only [he r ⟨hr.1,hr.2.le⟩,hp,hq,hf,mul_le_mul_of_nonneg_left hw (pow_nonneg hr.1.le N)]


end ContactSequence

end Study
end System
end STLC3
