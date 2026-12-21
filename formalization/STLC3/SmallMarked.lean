/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TinyRadius
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System.Ray
variable {m : ℕ} {X : System m} {L : Axis} {R C p ε K b J : ℝ}
    {f : ℝ → ℝ} {q : ℝ → State}

open Tame RayHeight

lemma Marked.small (h : Marked X L R q) :
    Tiny fun ε p => ∀ δ : ℝ, 0 < δ → ∃ T d, X.Route L R 0 (q p) T d δ ∧ T+d ≤ ε := by
  obtain ⟨n,k,hn,C,hC,he⟩ := h
  have ht := ((root_near hn).mono_right nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at ht
  have hk : Radius.one.known (fun x => C*root n x) :=
    Radius.one.mul (Radius.one.const C) (Radius.one.root hn Radius.identity eventually_mem_nhdsWithin)
  apply ((Tiny.limit hk ht).and (Tiny.eventually ((root_near hn).eventually he))).mono
  intro ε p _ hp h δ hδ
  obtain ⟨T,d,hr,_,hd⟩ := h.2 δ hδ
  rw [root_pow hn hp.le] at hr
  exact ⟨T,d,hr,hd.trans ((le_abs_self _).trans h.1)⟩

theorem no_small {F : Frame} (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (hR : 0 ≤ R) : ∃ η : ℝ, 0 < η ∧ ∀ {C : ℝ} {g : ℝ → ℝ}, Radius.one.known g →
      (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s ∧ ∃ T d ε, X.Compensated F.Z R T d ε ∧
        T+d ≤ C*s ∧ g s ≤ d ∧ ε ≤ η*d) → False := by
  obtain ⟨b⟩ := badTimes_of_failure hf
  obtain ⟨η,hη,he⟩ := b.forbid_tests (E := ℝ) hX (F.Z_point 0 1)
    (fun x hx => (ho.coord x hx).direction) ho.up.direction hR
  refine ⟨η,hη,?_⟩
  intro C g hg h
  obtain ⟨k,_,hk⟩ := positive_floor hg (h.mono fun _ he => he.1)
  have hi : AnalyticAt ℝ (fun x : ℝ => x^k) 0 := analyticAt_id.fun_pow _
  have hp : FiniteTest (fun x : ℝ => 0 < x) := FiniteTest.lt analyticAt_const analyticAt_id
  suffices hn : ∀ᶠ s in 𝓝 (0:ℝ), ¬(0 < s) by
    obtain ⟨s,hs,hs'⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
      eventually_mem_nhdsWithin).exists
    exact hs hs'
  apply he hp hi one_pos C
  rw [eventually_nhdsWithin_iff] at h hk
  filter_upwards [h,hk] with s hs hk hs'
  obtain ⟨_,T,d,ε,hr,ht,hd,hε⟩ := hs hs'
  rw [Real.rpow_one,Real.norm_of_nonneg hs'.le]
  exact ⟨pow_pos hs' k,T,d,ε,by linarith only [ht,hr.2.1],by linarith only [ht,hr.1],
    (hk hs').trans hd,hε,hr⟩
end System.Ray
end STLC3
