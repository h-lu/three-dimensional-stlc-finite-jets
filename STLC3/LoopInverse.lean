/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopColumn
public import STLC3.Implicit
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

variable {G : LoopDomain → State}

lemma inverse_columns {v w : Plane} (hv : v ≠ 0) (hw : ∀ a : ℝ, w ≠ a • v) :
    ∃ L : Plane →L[ℝ] Params, ∀ y, (L y).1 • v + (L y).2 • w = y := by
  let T : Params →ₗ[ℝ] Plane :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  have ht : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ (h : a • v+b • w = 0)
    by_cases hb : b = 0
    · rw [hb,zero_smul,add_zero] at h
      exact Prod.ext ((smul_eq_zero.mp h).resolve_right hv) hb
    exfalso
    apply hw (b⁻¹ * -a)
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ hb]
  have hr : Module.finrank ℝ Params = Module.finrank ℝ Plane := by
    simp [Params,Plane,Module.finrank_prod]
  let E := LinearMap.linearEquivOfInjective T ht hr
  exact ⟨E.symm.toContinuousLinearEquiv.toContinuousLinearMap,E.apply_symm_apply⟩

abbrev Slot := (ℝ × State) × Plane

theorem Normalized.solve (hg : Normalized M Q k V W G)
    (hv : F.P V ≠ 0) (hw : ∀ a : ℝ, F.P W ≠ a • F.P V) :
    ∃ Y : Slot → State, AnalyticAt ℝ Y 0 ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), Y ((s,0),0) = 0) ∧
      (∀ᶠ p : Slot in 𝓝 0, F.P (Y p) = p.2) ∧
      ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ p : State × Plane in 𝓝 0,
        M.upto (t,Q s+s^k • p.1,Q s+s^k • p.1+s^k • Y ((s,p.1),p.2)) := by
  obtain ⟨L,hL⟩ := inverse_columns hv hw
  let S := fun p : Slot => (p.1.1,p.1.2,L p.2)
  have hs : AnalyticAt ℝ S 0 :=
    ((analytic_fst _).comp (analytic_fst _)).prod
      (((analytic_snd _).comp (analytic_fst _)).prod ((L.analyticAt _).comp (analytic_snd _)))
  have hs₀ : S 0 = 0 := by simp [S]
  let B := fun p : Slot => F.P (G (S p))
  have hb : AnalyticAt ℝ B 0 := (F.P.analyticAt _).comp
    ((show AnalyticAt ℝ G (S 0) by rw [hs₀]; exact hg.analytic).comp hs)
  have h₀ : ∀ᶠ y in 𝓝 (0:Plane), B (0,y) = y := by
    have ht := (L.continuous.tendsto 0)
    rw [map_zero] at ht
    filter_upwards [ht.eventually hg.shape] with y hy
    change F.P (G (0,0,L y)) = y
    rw [hy,map_add,map_smul,map_smul,hL]
  obtain ⟨g,hg',hg₀,hi,hi'⟩ := implicit_id hb h₀
  let J := fun p : Slot => (p.1.1,p.1.2,L (g p))
  have hJ : AnalyticAt ℝ J 0 :=
    ((analytic_fst _).comp (analytic_fst _)).prod
      (((analytic_snd _).comp (analytic_fst _)).prod ((L.analyticAt _).comp hg'))
  have hJ₀ : J 0 = 0 := by simp [J,hg₀]
  have ht : Tendsto (fun s : ℝ => ((s,(0:State)),(0:Plane))) (𝓝[>] 0) (𝓝 0) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds).prodMk_nhds
      tendsto_const_nhds
  have hbase : ∀ᶠ s in 𝓝[>] (0:ℝ), g ((s,0),0) = 0 := by
    filter_upwards [ht.eventually hi',hg.zero] with s hin hz
    have hb₀ : B ((s,0),0) = 0 := by
      change F.P (G (s,0,L 0)) = 0
      rw [map_zero,hz,map_zero]
    change g ((s,0),B ((s,0),0)) = 0 at hin
    rwa [hb₀] at hin
  refine ⟨G ∘ J,(show AnalyticAt ℝ G (J 0) by rw [hJ₀]; exact hg.analytic).comp hJ,?_,hi,?_⟩
  · filter_upwards [hbase,hg.zero] with s hin hz
    change G (s,0,L (g ((s,0),0))) = 0
    rw [hin,map_zero,hz]
  intro t hp
  filter_upwards [hbase,hg.move t hp,ht.eventually hg'.eventually_analyticAt]
    with s hin hm ha
  have h₁ : Tendsto (fun p : State × Plane => ((s,p.1),p.2)) (𝓝 0) (𝓝 ((s,0),0)) :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
  have h₂ := ha.continuousAt.tendsto.comp h₁
  rw [hin] at h₂
  have h₃ := (L.continuous.tendsto 0).comp h₂
  rw [map_zero] at h₃
  exact (continuousAt_fst.prodMk_nhds h₃).eventually hm


end Study
end System
end STLC3
