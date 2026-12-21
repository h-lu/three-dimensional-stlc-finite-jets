/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayChain
public import STLC3.FamilyComparison
public import STLC3.PriceRoot
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System.Ray

variable {m : ℕ} {X : System m} {F : Frame} {R S : ℝ} {L : State →L[ℝ] ℝ}
    {q : ℝ → State}

lemma Marked.widen (h : Marked X L R q) (hrs : R ≤ S) : Marked X L S q := by
  obtain ⟨n,k,hn,C,hC,h⟩ := h
  refine ⟨n,k,hn,C,hC,?_⟩
  filter_upwards [h] with s hs ε he
  obtain ⟨T,d,hr,ht⟩ := hs ε he
  exact ⟨T,d,hr.widen hrs,ht⟩

/-- Match two possibly different ramifications without choosing
fractional powers or taking any limit of controls. -/
theorem Marked.roundtrip (h : Marked X L R q) (hb : Marked X.opposite (-L) R q) :
    ∃ k : ℕ, ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ T d, X.Compensated L R T d ε ∧ s^k ≤ d ∧ T+d ≤ C*s := by
  obtain ⟨n,k,hn,C,hC,ha⟩ := h
  obtain ⟨l,_,hl,D,hD,hb⟩ := hb
  refine ⟨l*k,C+D,?_⟩
  filter_upwards [(Param.pow_near hl).eventually ha,(Param.pow_near hn).eventually hb,
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs ht hs' ε hε
  obtain ⟨t,d,hr,hd,h₁⟩ := hs (ε/2) (half_pos hε)
  obtain ⟨u,e,hg,_,h₂⟩ := ht (ε/2) (half_pos hε)
  have hg' : X.Route L R (q ((s^l)^n)) 0 u e (ε/2) := by
    rw [← pow_mul,mul_comm l,pow_mul]
    simpa only [opposite_opposite,neg_neg] using hg.reflect
  have h₃ := (hr.join hg').compensated
  rw [add_halves] at h₃
  refine ⟨_,_,h₃,?_,?_⟩
  · rw [pow_mul]
    exact hd.trans (le_add_of_nonneg_right hg.mass_nonneg)
  have hu := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hs'.1.le hs'.2.le hl.ne') hC.le)
  have hv := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hs'.1.le hs'.2.le hn.ne') hD.le)
  linarith only [hu,hv]

theorem no_roundtrip (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (hR : 0 ≤ R) {k : ℕ} {C : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ T d, X.Compensated F.Z R T d ε ∧ s^k ≤ d ∧ T+d ≤ C*s) : False := by
  obtain ⟨b⟩ := badTimes_of_failure hf
  obtain ⟨η,hη,he⟩ := b.forbid_tests (E := ℝ) hX (F.Z_point 0 1)
    (fun x hx => (ho.coord x hx).direction) ho.up.direction hR
  have hi : AnalyticAt ℝ (fun x : ℝ => x^k) 0 := analyticAt_id.fun_pow _
  have hp : FiniteTest (fun x : ℝ => 0 < x) := FiniteTest.lt analyticAt_const analyticAt_id
  suffices hn : ∀ᶠ s in 𝓝 (0:ℝ), ¬(0 < s) by
    obtain ⟨s,hs,hs'⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
      eventually_mem_nhdsWithin).exists
    exact hs hs'
  apply he hp hi one_pos C
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with s hs hs'
  have h₁ := pow_pos hs' k
  obtain ⟨T,d,hr,hd,ht⟩ := hs hs' _ (mul_pos hη h₁)
  rw [Real.rpow_one,Real.norm_of_nonneg hs'.le]
  exact ⟨h₁,T,d,_,by linarith only [ht,hr.2.1],by linarith only [ht,hr.1],
    hd,mul_le_mul_of_nonneg_left hd hη.le,hr⟩

theorem Marked.disjoint (h : Marked X F.Z R q) (hb : Marked X.opposite (-F.Z) S q)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall) : False := by
  let A := max (max R S) 0
  have ha : R ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hc : S ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨_,_,hr⟩ := (h.widen ha).roundtrip (hb.widen hc)
  exact no_roundtrip ho hX hf (le_max_right _ _) hr

end System.Ray
end STLC3
