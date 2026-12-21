/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JumpWord

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Sturm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → E} {m : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {R : ℝ}
    {P : E → Prop} {a b : E → State} {T d : E → ℝ}

lemma Sturm.tests_map (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 = 0) (u : Ultrafilter H) :
    Tendsto f (tests u) (tests (Ultrafilter.map f u)) := by
  rintro s ⟨ι,hi,g,σ,hg,hu,hs⟩
  rw [mem_map]
  rw [Ultrafilter.coe_map,eventually_map] at hu
  exact ⟨ι,hi,fun i => g i ∘ f,σ,fun i =>
    (show AnalyticAt ℝ (g i) (f 0) by rw [hf₀]; exact hg i).comp hf,
    hu,fun x hx => hs (f x) hx⟩

lemma FiniteTest.pull (h : FiniteTest P) (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 = 0) :
    FiniteTest (fun x => P (f x)) := by
  intro u
  obtain ⟨b,hb⟩ := h (Ultrafilter.map f u)
  have hn := hf.continuousAt.tendsto
  rw [hf₀] at hn
  exact ⟨b,((tests_map hf hf₀ u).inf hn).eventually hb⟩

namespace System.RouteFamily

lemma pull (h : X.RouteFamily L R P a b T d) (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 = 0) :
    X.RouteFamily L R (P ∘ f) (a ∘ f) (b ∘ f) (T ∘ f) (d ∘ f) := by
  have ht := hf.continuousAt.tendsto
  rw [hf₀] at ht
  exact ⟨h.test.pull hf hf₀,(show AnalyticAt ℝ T (f 0) by rw [hf₀]; exact h.time).comp hf,
    by simp [hf₀,h.time_zero],(show AnalyticAt ℝ d (f 0) by rw [hf₀]; exact h.mass).comp hf,
    by simp [hf₀,h.mass_zero],ht.eventually h.actual⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {F : Frame}
    {q : H → State} {Q : H → Prop} {T' e : H → ℝ}

theorem compare_pair (hp : X.RouteFamily F.Z R P (fun _ => 0) b T d)
    (hq : X.opposite.RouteFamily (-F.Z) R Q (fun _ => 0) q T' e)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hb : AnalyticAt ℝ b 0) (hb₀ : b 0 = 0) (ha : AnalyticAt ℝ q 0) (ha₀ : q 0 = 0)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in 𝓝 (0:E × H), P z.1 → Q z.2 → F.gain c (b z.1) (q z.2) ≤ 0 := by
  have h₁ := hp.pull (f := Prod.fst) (analytic_fst (0:E × H)) rfl
  have h₂ := hq.pull (f := Prod.snd) (analytic_snd (0:E × H)) rfl
  have ha' := ha.comp (x := (0:E × H)) (f := Prod.snd) (analytic_snd _)
  have hb' := hb.comp (x := (0:E × H)) (f := Prod.fst) (analytic_fst _)
  exact h₁.gain_nonpos h₂ ho hX hfail (ha'.fun_sub hb') (ha₀.trans hb₀.symm) hc

end System.RouteFamily

namespace JumpWord

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {F : Frame}

theorem compare (ho : F.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    {w : JumpWord m E} {v : JumpWord m H} (hw : w.Based) (hv : v.Based)
    (R : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in 𝓝 (0:E × H), w.Allowed F.Z R z.1 → v.Allowed (-F.Z) R z.2 →
      F.gain c (w.finish X z.1 0) (v.finish X.opposite z.2 0) ≤ 0 := by
  obtain ⟨ha,ha₀,hp⟩ := family (L := F.Z) (R := R) (X := X) hw
    (analyticAt_const (v := 0)) rfl
  obtain ⟨hb,hb₀,hq⟩ := family (L := -F.Z) (R := R) (X := X.opposite) hv
    (analyticAt_const (v := 0)) rfl
  exact hp.compare_pair hq ho hX hfail ha ha₀ hb hb₀ hc

end JumpWord
end STLC3
