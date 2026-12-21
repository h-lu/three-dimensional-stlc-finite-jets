/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandFront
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

variable {S U : ℝ → Set State}

lemma buffers (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) (n : ℕ) :
    ∃ d : ℕ, 1 < d ∧ ∀ᶠ i in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ),
      H.U i r+r^d ∈ H.strip n r ∧ H.D i r-r^d ∈ H.strip n r := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max 1 (H.mid n:ℝ))
  have hd₁ : 1 < d := by exact_mod_cast (le_max_left _ _).trans_lt hd
  have hd₂ := (le_max_right _ _).trans_lt hd
  refine ⟨d,hd₁,?_⟩
  filter_upwards [eventually_gt_atTop n,(H.grows ha hc).eventually
    (eventually_gt_atTop (d:ℝ))] with i hi hk
  filter_upwards [H.inside_tail hd₂ (Nat.lt_succ_of_lt hi),Ioo_mem_nhdsGT one_pos]
    with r hh hr
  have ht : r^(H.k i:ℝ) ≤ r^d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hk.le
  have hv (w : ℝ) (hw : |w-H.P (i+1) r| ≤ 2*r^d) : w ∈ H.strip n r := by
    have hp := pow_pos hr.1 d
    have he := hh ((w-H.P (i+1) r)/r^d)
      (by rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp])
    rwa [mul_div_cancel₀ _ hp.ne',add_sub_cancel] at he
  have he₁ : H.U i r+r^d-H.P (i+1) r = r^(H.k i:ℝ)+r^d := by
    rw [H.step,U,shift,shift]
    ring
  have he₂ : H.D i r-r^d-H.P (i+1) r = -(r^(H.k i:ℝ)+r^d) := by
    rw [H.step,D,shift,shift]
    ring
  have he : |r^(H.k i:ℝ)+r^d| ≤ 2*r^d := by
    rw [abs_of_nonneg (by have := hr.1; positivity)]
    linarith only [ht]
  exact ⟨hv _ (by rwa [he₁]),hv _ (by rwa [he₂,abs_neg])⟩

/-- Both inequalities of (directgap), without taking extrema over
sources or assuming compactness of the source families. -/
theorem direct_gap (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hs : X.Front A.frame.Z R S) (hu : X.opposite.Front (-A.frame.Z) C U) (hp : 0 < a) :
    ∃ d : ℕ, 1 < d ∧ ∀ᶠ i in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ x ∈ S t, H.U i r+r^d ≤ A.frame.Z x + a*‖A.frame.P x-r • A.dir‖) ∧
      (∀ x ∈ U t, A.frame.Z x-a*‖A.frame.P x-r • A.dir‖ ≤ H.D i r-r^d) := by
  obtain ⟨n,hn⟩ := (H.from_front ha hc ho hX hfail hs hp).and
    (H.to_front ha hc ho hX hfail hu hp)
  obtain ⟨d,hd,he⟩ := H.buffers ha hc n
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with i hi
  filter_upwards [eventually_curry_iff.mp hn] with t ht
  filter_upwards [ht,hi] with r ht hr
  constructor
  · intro x hx
    have h := (ht _ hr.1).1 x hx
    simp only [Frame.gain,centre,A.height,A.plane] at h
    linarith only [h]
  intro x hx
  have h := (ht _ hr.2).2 x hx
  simp only [Frame.gain,centre,A.height,A.plane] at h
  rw [norm_sub_rev] at h
  linarith only [h]


end ContactSequence

end Study
end System
end STLC3
