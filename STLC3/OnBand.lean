/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandWitness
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

variable {G : (ℝ × ℝ) × ℝ → ℝ} {M : ℝ × ℝ → ℝ}

variable {P : BandPoint → Prop}

lemma on_shift {n : ℕ} (hi : n < i) (b : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), shift (H.P i) (H.k i) b r ∈ H.strip n r := by
  obtain ⟨K,hK,he⟩ := H.P_tail hi
  have hl : (H.mid n:ℝ) < H.k (n+1) := by exact_mod_cast H.mid_lt n
  have hl' := hl.trans_le (Rat.cast_mono (H.strict.monotone hi))
  filter_upwards [power_lt hl (2*K),power_lt hl' (2*|b|),Ioo_mem_nhdsGT one_pos]
    with r h₁ h₂ hr
  apply mem_strip.mpr
  rw [shift,add_sub_right_comm]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
  linarith only [h₁,h₂,he r ⟨hr.1,hr.2.le⟩]

lemma on_U (h : ∀ᶠ z in H.band, P z) :
    ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), P ((t,r),H.U i r) := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [eventually_gt_atTop n] with i hi
  filter_upwards [eventually_curry_iff.mp hn] with t ht
  filter_upwards [ht,on_shift (H := H) hi (H.c i+1)] with r hr he
  exact hr _ he

lemma on_D (h : ∀ᶠ z in H.band, P z) :
    ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), P ((t,r),H.D i r) := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [eventually_gt_atTop n] with i hi
  filter_upwards [eventually_curry_iff.mp hn] with t ht
  filter_upwards [ht,on_shift (H := H) hi (H.c i-1)] with r hr he
  exact hr _ he

lemma eventually_band_of_U (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hp : Rel P)
    (h : ∃ᶠ i in atTop, ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ), P ((t,r),H.U i r)) :
    ∀ᶠ z in H.band, P z := by
  rcases H.band_fixed_rel ha hc hp with h'|h'
  · exact h'
  obtain ⟨i,hi,hi'⟩ := (h.and_eventually (on_U h')).exists
  obtain ⟨t,ht,ht'⟩ := (hi.and_eventually hi').exists
  exact (ht ht').elim

lemma gap_small (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), H.U i r-H.D i r < r^n := by
  filter_upwards [(H.grows ha hc).eventually (eventually_gt_atTop (n:ℝ))] with i hi
  filter_upwards [power_lt hi 2] with r hr
  rwa [H.gap,← Real.rpow_natCast]

lemma band_eps (H : ContactSequence A) :
    Tendsto (fun z => z.1.1) H.band (𝓝[>] (0:ℝ)) := (fst (𝓝[>] (0:ℝ))).comp H.proj

lemma band_height (H : ContactSequence A) : Tendsto Prod.snd H.band (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := ((H.puiseux 1).limit.abs.add (power_zero (a := (H.mid 0:ℝ)) (by
    exact_mod_cast (H.pos 0).trans (H.lt_mid 0)))).comp H.band_rad
  rw [abs_zero,add_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [H.band_mem 0] with z hz
  rw [sub_zero]
  exact (norm_le_norm_sub_add z.2 (H.P 1 z.1.2)).trans (by
    rw [add_comm]
    exact add_le_add le_rfl (mem_strip.mp hz))


end ContactSequence

end Study
end System
end STLC3
