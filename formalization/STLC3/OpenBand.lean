/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopScale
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

variable {M : Move} {k : ℕ} {V W : State} {Q : ℝ → State}

/-- The nonnegative terminal penalty for all nearby initial data. -/
def ProtectedRay (A : Study) (M : Move) (t : ℝ) (f : ℝ → ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ p : ℝ × ℝ in 𝓝 (r,f r),
    ∀ x, M.upto (t,A.atRay p.1 p.2,x) → A.frame.gain 1 x (A.atRay p.1 p.2) ≤ 0

lemma ProtectedRay.centre (h : A.ProtectedRay M t f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, M.upto (t,A.atRay r (f r),x) →
      A.frame.gain 1 x (A.atRay r (f r)) ≤ 0 :=
  h.mono fun _ hh => hh.self_of_nhds

namespace ContactSequence

lemma contP (H : ContactSequence A) (i : ℕ) : Continuous (H.P i) := by
  induction i with
  | zero => rw [H.start]; exact continuous_const
  | succ i ih =>
    rw [H.step]
    exact ih.add (continuous_const.mul
      (continuous_id.rpow_const fun _ => Or.inr (by exact_mod_cast (H.pos i).le)))

lemma open_band (H : ContactSequence A) {i n : ℕ} (hi : n < i) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ p : ℝ × ℝ in 𝓝 (r,H.U i r), p.2 ∈ H.strip n p.1 := by
  obtain ⟨K,hK,he⟩ := H.P_tail hi
  have hl : (H.mid n:ℝ) < H.k (n+1) := by exact_mod_cast H.mid_lt n
  have hl' := hl.trans_le (Rat.cast_mono (H.strict.monotone hi))
  filter_upwards [power_lt hl (2*K),power_lt hl' (2*|H.c i+1|),Ioo_mem_nhdsGT one_pos]
    with r h₁ h₂ hr
  have ht : |H.U i r-H.P (n+1) r| < r^(H.mid n:ℝ) := by
    rw [U,shift,add_sub_right_comm]
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
    linarith only [h₁,h₂,he r ⟨hr.1,hr.2.le⟩]
  have hL : Continuous (fun p : ℝ × ℝ => |p.2-H.P (n+1) p.1|) :=
    (continuous_snd.sub ((H.contP _).comp continuous_fst)).abs
  have hR : Continuous (fun p : ℝ × ℝ => p.1^(H.mid n:ℝ)) :=
    continuous_fst.rpow_const fun _ => Or.inr
      (by exact_mod_cast ((H.pos n).trans (H.lt_mid n)).le)
  exact ((isOpen_lt hL hR).eventually_mem (x := (r,H.U i r)) ht).mono
    fun _ hh => mem_strip.mpr (le_of_lt hh)

lemma protect (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in atTop, A.ProtectedRay M t (H.U i) := by
  obtain ⟨n,hn⟩ := H.band_no_gain ha hc ho hX hfail hm one_pos
  obtain ⟨t,ht,hp⟩ := ((eventually_curry_iff.mp hn).and eventually_mem_nhdsWithin).exists
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨t,hp,?_⟩
  filter_upwards [eventually_gt_atTop n] with i hi
  filter_upwards [H.open_band hi,Ioo_mem_nhdsGT hδ] with r hr he
  filter_upwards [hr,continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds he)]
    with p hh hp
  exact hd hp _ hh

end ContactSequence

end Study
end System
end STLC3
