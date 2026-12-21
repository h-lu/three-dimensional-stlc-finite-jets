/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {u : Control m} {T : ℝ}

/-- An evaluated list of vertex labels and durations. -/
abbrev Schedule (m : ℕ) := Word m Unit

def exposure (u : Control m) (T : ℝ) (j : Label m) : ℝ :=
  ∫ t in (0:ℝ)..T, weight (u t) j

lemma weight_int (hu : Admissible u T) (hT : 0 ≤ T) (j : Label m) :
    IntervalIntegrable (fun t => weight (u t) j) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  apply IntegrableOn.of_bound measure_Icc_lt_top
    (weight_aemeasurable hu j).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hs := weight_simplex (hu.2 t ht)
  rw [Real.norm_of_nonneg (hs.nonneg j)]
  exact (Finset.single_le_sum (f := weight (u t)) (fun i _ => hs.nonneg i)
    (Finset.mem_univ j)).trans_eq hs.sum

lemma exposure_nonneg (hu : Admissible u T) (hT : 0 ≤ T) (j : Label m) :
    0 ≤ exposure u T j :=
  intervalIntegral.integral_nonneg hT (fun _ ht => (weight_simplex (hu.2 _ ht)).nonneg j)

lemma exposure_sum (hu : Admissible u T) (hT : 0 ≤ T) : ∑ j, exposure u T j = T := by
  unfold exposure
  rw [← intervalIntegral.integral_finsetSum (f := fun j t => weight (u t) j)
    (fun j _ => weight_int hu hT j)]
  have he : EqOn (fun t => ∑ j, weight (u t) j) (fun _ => (1:ℝ)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht => (weight_simplex (hu.2 t ht)).sum
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const]
  simp

namespace System

variable {X : System m}

lemma exposure_velocity (X : System m) (hu : Admissible u T) (hT : 0 ≤ T) (a : State) :
    (∫ t in (0:ℝ)..T, X.velocity (u t) a) = ∑ j, exposure u T j • X.vertex j a := by
  have he : EqOn (fun t => X.velocity (u t) a)
      (fun t => ∑ j, weight (u t) j • X.vertex j a) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht => X.velocity_eq_vertices (hu.2 t ht) a
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum
    (f := fun j t => weight (u t) j • X.vertex j a)
    (fun j _ => (weight_int hu hT j).smul_continuousOn continuousOn_const)]
  exact Finset.sum_congr rfl (fun _ _ => intervalIntegral.integral_smul_const _ _)

/-- First-order displacement with the initial state frozen. -/
theorem Solves.frozen (B : Region X) {a : State} {q : ℝ → State}
    (hT : 0 ≤ T) (hu : Admissible u T) (hq : X.Solves u a T q)
    (hb : ∀ r ∈ Icc 0 T, ‖q r‖ ≤ B.r) :
    ‖q T - a - ∫ r in (0:ℝ)..T, X.velocity (u r) a‖ ≤ B.K * B.M * T^2 := by
  have ha := hb 0 (left_mem_Icc.mpr hT)
  rw [hq.initial] at ha
  have he := hq.integral B hu hb (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  rw [hq.initial] at he
  have hi := B.integrable hT hu (q := fun _ => a) continuousOn_const (fun _ _ => ha)
  rw [he, ← intervalIntegral.integral_sub (B.integrable hT hu hq.continuousOn hb) hi]
  have hbound (r : ℝ) (hr : r ∈ uIoc 0 T) :
      ‖X.velocity (u r) (q r) - X.velocity (u r) a‖ ≤ B.K * (B.M*T) := by
    have hr' : r ∈ Icc 0 T := by simpa [uIcc_of_le hT] using uIoc_subset_uIcc hr
    have hstep := hq.step B hu hb (left_mem_Icc.mpr hT) hr'
    rw [hq.initial, sub_zero, abs_of_nonneg hr'.1] at hstep
    exact (B.lip (hu.2 r hr') (hb r hr') ha).trans (mul_le_mul_of_nonneg_left
      (hstep.trans (mul_le_mul_of_nonneg_left hr'.2 B.Mpos.le)) B.Kpos.le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [sub_zero, abs_of_nonneg hT]
  exact le_of_eq (by ring)

end System

namespace Word

def block (d : Label m → ℝ) : Schedule m :=
  (Finset.univ : Finset (Label m)).toList.map (fun j => (j, fun _ => d j))

def frozen (w : Schedule m) (X : System m) (a : State) :=
  (w.map (fun j => j.2 () • X.vertex j.1 a)).sum

lemma block_positive {d : Label m → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (block d).Positive () := by
  intro z hz
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  exact hd j

lemma block_time (d : Label m → ℝ) : (block d).time () = ∑ j, d j := by
  simp only [time, block, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

lemma block_frozen (d : Label m → ℝ) (X : System m) (a : State) :
    (block d).frozen X a = ∑ j, d j • X.vertex j a := by
  simp only [frozen, block, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]


lemma play_integral {X : System m} (B : X.Region) {a : State} (ha : ‖a‖ ≤ B.r)
    {w : Schedule m} (hw : w.Positive ()) :
    (∫ r in (0:ℝ)..w.time (), X.velocity (w.play () r) a) = w.frozen X a := by
  induction w with
  | nil => simp [frozen]
  | cons j w ih =>
    obtain ⟨hj, hn⟩ := positive_cons.mp hw
    let s := j.2 ()
    let t := Word.time w ()
    let f := fun r => X.velocity (play (j::w) () r) a
    have ht : 0 ≤ t := hn.time_nonneg
    have hst := add_nonneg hj ht
    have hi : IntervalIntegrable f volume 0 (s+t) :=
      B.integrable hst ((play (j::w) ()).admissible _) (q := fun _ => a)
        continuousOn_const (fun _ _ => ha)
    have hmem : s ∈ Icc 0 (s+t) := ⟨hj, le_add_of_nonneg_right ht⟩
    have h₁ : (∫ r in (0:ℝ)..s, f r) = s • X.vertex j.1 a := by
      have he : EqOn f (fun _ => X.vertex j.1 a) (uIcc 0 s) := by
        rw [uIcc_of_le hj]
        intro r hr
        unfold f
        rw [play_first hr.2]
        rfl
      rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, sub_zero]
    have h₂ : (∫ r in s..(s+t), f r) = Word.frozen w X a := by
      rw [add_comm s t]
      have hh := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := t) f s
      rw [zero_add] at hh
      rw [← hh, ← ih hn]
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall (fun r hr => ?_)
      rw [uIoc_of_le ht] at hr
      unfold f
      rw [play_rest hr.1]
    rw [time_cons]
    change (∫ r in (0:ℝ)..s+t, f r) = s • X.vertex j.1 a + Word.frozen w X a
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (subinterval hi (left_mem_Icc.mpr hst) hmem)
      (subinterval hi hmem (right_mem_Icc.mpr hst)), h₁, h₂]

end Word
end STLC3
