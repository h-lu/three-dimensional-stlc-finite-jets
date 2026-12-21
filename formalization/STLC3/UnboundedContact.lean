/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThresholdWindow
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

variable {T : RayArgs → ℝ}
variable {δ : ℚ}

lemma optimize_match (hm : H.Matches T n j ε q) (ht : RegularThreshold T ε q)
    (he : 0 < q) (ha : a ∈ Icc (0:ℝ) 1)
    (hs : ∃ d ∈ Ioc (0:ℝ) 1, |d-a| ≤ q^(δ:ℝ) ∧ H.residual T n ε q d ≤ q^(j:ℝ))
    (hv : ∀ d, |d-a| ≤ q^(δ:ℝ) →
      |(H.Q n q d-H.Q l q d)-(H.Q n q a-H.Q l q a)| ≤ q^(j:ℝ)) :
    |H.optimize T l δ (((ε,a),q),H.P n q) - (H.Q n q a-H.Q l q a)| ≤ 2*q^(j:ℝ) := by
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    apply le_csInf (H.candidates_nonempty ha he l δ T ε _)
    rintro _ ⟨d,hd,hδ,rfl⟩
    have h₁ := hm.1 d hd
    unfold residual at h₁
    linarith only [h₁,(abs_le.mp (hv d hδ)).1]
  obtain ⟨d,hd,hδ,hg⟩ := hs
  have h₁ : H.optimize T l δ (((ε,a),q),H.P n q) ≤ T (((ε,d),q),H.P n q) - H.Q l q d :=
    csInf_le (H.candidates_bdd ht l δ a _) ⟨d,hd,hδ,rfl⟩
  unfold residual at hg
  linarith only [h₁,hg,(abs_le.mp (hv d hδ)).2]

/-- A bounded increasing sequence of contact orders is impossible.
The first use of fixed-ratio separation localizes the moving ratio.
The second applies after optimization around its limiting value. -/
theorem unbounded (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) :
    ¬ H.Bounded := by
  intro h
  obtain ⟨T,ht⟩ := H.envelope ha hc
  obtain ⟨m,δ,hδ,hm⟩ := h.locate ht
  obtain ⟨l,hl,he⟩ := h.near (by exact_mod_cast hδ : (0:ℝ) < δ) m
  obtain ⟨i,hi,hgap⟩ := h.fixed_ratio (H.optimize_func ht.func l δ) l
  have hj := H.mid_lt i
  have hj' : H.k m ≤ H.mid i := (H.strict.monotone (hl.trans hi)).trans (H.lt_mid i).le
  obtain ⟨ε,hr,hh,a,ha',hw⟩ := (ht.regular.and ((ht.approx _ _ hj).and (hm _ _ hj' hj))).exists
  apply hgap _ (H.optimize_lip l δ hr ha') _ (H.mult_one ha') _ (Nat.lt_succ_self i)
  apply higher_contact (c := 2) (H.lt_mid i)
  have he' : H.mid i < H.k l + δ := hj.trans (by exact_mod_cast he (i+1))
  have hu := H.Q_moving (hi.trans (Nat.le_succ i)) a hδ he'
  filter_upwards [hr,hh,hw,hu,self_mem_nhdsWithin] with q hr hh hw hu hq
  exact optimize_match hh hr hq ha' hw hu

theorem grows (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) :
    Tendsto (fun n => (H.k n:ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro a
  obtain ⟨n,hn⟩ : ∃ n, a < (H.k n:ℝ) := by
    by_contra! hh
    exact H.unbounded ha hc ⟨a,by rintro _ ⟨i,rfl⟩; exact hh i⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans (Rat.cast_mono (H.strict.monotone hm))

end ContactSequence

end Study
end System
end STLC3
