/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayDifference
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

variable {M : Move} {K L δ γ s : ℝ}

lemma near_U (hk : (n:ℝ) < H.k i) : Near (H.U i) (H.P i) n := by
  filter_upwards [power_lt hk |H.c i+1|,self_mem_nhdsWithin] with r hh hr
  rw [Real.rpow_natCast] at hh
  rw [U,shift,abs_sub_comm,add_sub_cancel_left,abs_mul,abs_of_pos
    (Real.rpow_pos_of_pos hr _)]
  exact hh.le

lemma Variations.approx (h : H.Variations M) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (ht : 0 < t)
    (hs : ∀ᶠ p in H.band, A.Safe M t p.1.2 p.2) :
    H.Approximates (A.slope M t) := by
  obtain ⟨n,hn⟩ := h.budgets ha hc hm.upto.tame
  apply H.approximates_of_frequent ha hc
  intro k
  let j := n+k+2
  have hj : 1 < j := by unfold j; omega
  apply Eventually.frequently
  filter_upwards [on_U (hn.and hs),H.gap_small ha hc (2*j+1),
    (H.grows ha hc).eventually (eventually_gt_atTop (k:ℝ))] with i hi he hk
  refine ⟨H.U i,(H.puiseuxU i).known,near_U hk,?_⟩
  have hb := (H.upper i).compare (H.lower i) ha (H.puiseuxU i) (H.puiseuxD i)
    ho hX hfail hm one_pos
  obtain ⟨s,hi,⟨R,hR,hb⟩,hs⟩ := (hi.and (hb.and (Ioo_mem_nhdsGT ht))).exists
  filter_upwards [hi,Ioo_mem_nhdsGT hR,H.taylor_both i hj,gap_both hj hR he,
    Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num)] with r hi hr ht hg hp
  obtain ⟨⟨a,δ,hδ,ha⟩,hs'⟩ := hi
  have h₁ : r ≤ 1 := by linarith [hp.2]
  have h₂ : r^j ≤ δ := (pow_le_pow_of_le_one hp.1.le h₁
    (show n ≤ j by unfold j; omega)).trans hδ.le
  rw [← ha.eq_slope hr.1 hs' hs.2.le]
  refine step_derivative ha ⟨hr.1,h₁⟩ (pow_pos hr.1 j) h₂ ht ?_ (step_cost k n hp)
  intro d hd y hy
  obtain ⟨hh,hu⟩ := hg d hd
  have hm := hb r hr (r+d) hh _ hy
  rw [A.height,A.plane,sub_self,norm_zero,mul_zero,add_zero] at hm
  linarith only [hu,hm]

/-- End of the common-slope argument of §8. The comparison uses one
fixed slope function even when the displacements are made on much
smaller budgets, which can depend on the contact truncation. -/
theorem no_variations (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) : ¬H.Variations M := by
  intro h
  obtain ⟨t,hs,ht⟩ := ((band_fixed_time (H.safe ha hc ho hX hfail hm)).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨l,C,hC,hl⟩ := h.lip ha hc hm.upto.tame ht hs
  exact H.regODE ha hc (A.slope_func hm.upto.tame t) hC hl
    (h.approx ha hc ho hX hfail hm ht hs)


end ContactSequence

end Study
end System
end STLC3
