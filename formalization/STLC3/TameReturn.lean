/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SelectedArc
public import STLC3.RayRapid

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame Sturm

variable {m : ℕ} {X : System m} {F : Frame} {R : ℝ}

/-- Exclude a positive gain in any family admitting quantification. The
only quantities projected to are a budget and a lower bound on mass.
Neither the system's reachable set nor its controls need be tame. -/
theorem forbid_tame (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P : ℝ × ℝ → Prop}, Rel P →
      (∀ᶠ z in 𝓝 0, P z → 0 < z.2 ∧ ∃ τ d ε, X.Compensated F.Z R τ d ε ∧
        τ ≤ z.1 ∧ d ≤ z.1 ∧ z.2 ≤ d ∧ ε ≤ η*d) → ∀ᶠ z in 𝓝 0, ¬P z := by
  obtain ⟨b⟩ := badTimes_of_failure hf
  obtain ⟨η,hη,he⟩ := b.forbid_tests (E := ℝ) hX (F.Z_point 0 1)
    (fun x hx => (ho.coord x hx).direction) ho.up.direction hR
  refine ⟨η,hη,?_⟩
  intro P hP h
  by_contra hn
  obtain ⟨γ,hγ,h₀,hp⟩ := hP.arc hn
  obtain ⟨C,_,hc⟩ := linear_at_zero hγ h₀
  have ht := hγ.continuousAt.tendsto
  rw [h₀] at ht
  have hv : AnalyticAt ℝ (fun t => (γ t).2) 0 := (analytic_snd _).comp hγ
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ¬(0 < s) := by
    apply he (FiniteTest.lt analyticAt_const analyticAt_id) hv one_pos C
    rw [eventually_nhdsWithin_iff] at hp
    filter_upwards [hp,ht.eventually h,hc] with s hs hs' hs'' hpos
    obtain ⟨hg,τ,d,ε,hr,hτ,hd,hg',hε⟩ := hs' (hs hpos)
    rw [Prod.norm_def,max_le_iff] at hs''
    rw [Real.rpow_one]
    have h₁ := (le_abs_self _).trans hs''.1
    exact ⟨hg,τ,d,ε,hτ.trans h₁,hd.trans h₁,hg',hε,hr⟩
  obtain ⟨t,ht,ht'⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    eventually_mem_nhdsWithin).exists
  exact ht ht'

namespace Ray

variable {q : ℝ → State} {L : State →L[ℝ] ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem rapid_of_relation {P : E → Prop} {r ε d : E → ℝ} (hp : Rel P)
    (hr : AnalyticAt ℝ r 0) (hr₀ : r 0 = 0) (hε : AnalyticAt ℝ ε 0) (hε₀ : ε 0 = 0)
    (hd : AnalyticAt ℝ d 0) (he : ∃ᶠ z in 𝓝 0, P z)
    (hh : ∀ᶠ z in 𝓝 0, P z → Hit X L R q (r z) (ε z) (d z)) :
    Rapid X L R q := by
  obtain ⟨γ,hγ,hγ₀,hp⟩ := hp.arc he
  have ht := hγ.continuousAt.tendsto
  rw [hγ₀] at ht
  refine ⟨_,_,_,hr.comp_of_eq hγ hγ₀,by simp [hγ₀,hr₀],
    hε.comp_of_eq hγ hγ₀,by simp [hγ₀,hε₀],hd.comp_of_eq hγ hγ₀,?_⟩
  filter_upwards [hp,(ht.eventually hh).filter_mono nhdsWithin_le_nhds] with t hs ht
  exact ht hs

end Ray
end System
end STLC3
