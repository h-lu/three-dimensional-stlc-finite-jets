/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OpenBand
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

lemma allowed_limit {g : ℝ → State} (ht : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 V))
    (he : ∀ᶠ u in 𝓝[>] (0:ℝ), -F.Z (g u) ≤ ‖F.P (g u)‖) :
    -F.Z V ≤ ‖F.P V‖ :=
  le_of_tendsto_of_tendsto (F.Z.continuous.continuousAt.tendsto.comp ht).neg
    (F.P.continuous.continuousAt.tendsto.comp ht).norm he

lemma allowed_smul (ha : 0 < a) (he : F.gain 1 (x + a • y) x ≤ 0) :
    -F.Z y ≤ ‖F.P y‖ := by
  rw [Frame.gain,map_add,map_add,map_smul,map_smul,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg ha.le,smul_eq_mul] at he
  exact le_of_mul_le_mul_left (by linarith only [he]) ha

lemma Normalized.first (hg : Normalized M Q k V W G)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, M.upto (t,Q s,x) → F.gain 1 x (Q s) ≤ 0)
    (ht : 0 < t) (c : ℝ) : -F.Z (c • V) ≤ ‖F.P (c • V)‖ := by
  let g := fun p : ℝ × ℝ => G (p.1,0,c*p.2,0)
  have ha : AnalyticAt ℝ g 0 :=
    (show AnalyticAt ℝ G ((0:ℝ),(0:State),c*(0:ℝ),(0:ℝ)) by
      rw [mul_zero]; exact hg.analytic).comp (f := fun p : ℝ × ℝ => (p.1,0,c*p.2,0))
      ((analytic_fst _).prod (analyticAt_const.prod
        ((analyticAt_const.fun_mul (analytic_snd _)).prod analyticAt_const)))
  obtain ⟨J,hJ,hJ₀,he⟩ := factor_state ha
  have h₀ : J 0 1 = c • V := by
    rw [hJ₀]
    change deriv (fun u => g (0,u)) 0 = _
    apply HasDerivAt.deriv
    apply (show HasDerivAt (fun u : ℝ => (c*u) • V) (c • V) 0 by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul c).smul_const V)).congr_of_eventuallyEq
    have hl : Tendsto (fun u : ℝ => (c*u,(0:ℝ))) (𝓝 0) (𝓝 0) := by
      have h := (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_mul c
      rw [mul_zero] at h
      exact h.prodMk_nhds tendsto_const_nhds
    filter_upwards [hl.eventually hg.shape] with u hu
    simpa [g] using hu
  let j := fun p : ℝ × ℝ => J (p.1,p.2,0) 1
  have hj : AnalyticAt ℝ j 0 := analytic_eval
    (hJ.comp (f := fun p : ℝ × ℝ => (p.1,p.2,0)) ((analytic_fst _).prod
      ((analytic_snd _).prod analyticAt_const))) analyticAt_const
  have he' : ∀ᶠ p : ℝ × ℝ in 𝓝 0, g p - g (p.1,0) = p.2 • j p := by
    have hl : Tendsto (fun p : ℝ × ℝ => (p.1,p.2,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_const)
    filter_upwards [hl.eventually he] with p hh
    change g p - g (p.1,0) = J (p.1,p.2,0) (p.2-0) at hh
    dsimp only [j]
    rw [hh,sub_zero,← map_smul,smul_eq_mul,mul_one]
  have hl : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hv := hj.continuousAt.tendsto.comp hl
  rw [show j 0 = _ from h₀] at hv
  apply allowed_limit hv
  filter_upwards [sections he',hl.eventually hj.eventually_analyticAt,hg.move t ht,hp,
    hg.zero,self_mem_nhdsWithin] with s he ha hm hp hz hs
  have hb : Tendsto (fun u : ℝ => ((0:State),c*u,(0:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul c
    rw [mul_zero] at h
    exact tendsto_const_nhds.prodMk_nhds (h.prodMk_nhds tendsto_const_nhds)
  apply allowed_limit (ha.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)))
  filter_upwards [hb.eventually hm,he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with u hm he hu
  change M.upto (t,Q s+s^k • (0:State),Q s+s^k • (0:State)+s^k • g (s,u)) at hm
  have he₀ : g (s,0) = 0 := by simp only [g,mul_zero]; exact hz
  rw [he₀,sub_zero] at he
  rw [smul_zero,add_zero,he,smul_smul] at hm
  exact allowed_smul (mul_pos (pow_pos hs k) hu) (hp _ hm)



lemma Normalized.nonvertical (hg : Normalized M Q k V W G)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, M.upto (t,Q s,x) → F.gain 1 x (Q s) ≤ 0)
    (ht : 0 < t) (hv : V ≠ 0) : F.P V ≠ 0 := by
  intro he
  have h₁ := hg.first hp ht 1
  have h₂ := hg.first hp ht (-1)
  simp only [neg_smul,one_smul,map_neg,he,neg_zero,norm_zero,neg_neg] at h₁ h₂
  have hz : F.Z V = 0 := by linarith
  apply hv
  rw [← F.point_coord V,he,hz]
  exact F.symm.map_zero

lemma SplitLoop.parallel (D : A.SplitLoop M f) (h : Leading k D.delta V) :
    ∃ a : ℝ, a • A.dir = A.frame.P V := by
  let L := Submodule.span ℝ {A.dir}
  apply Submodule.mem_span_singleton.mp
  apply L.isClosed_of_finiteDimensional.mem_of_tendsto
    (A.frame.P.continuous.continuousAt.tendsto.comp h.scaled)
  filter_upwards [D.projected] with s hs
  obtain ⟨b,_,he⟩ := hs
  apply Submodule.mem_span_singleton.mpr
  exact ⟨(s^k)⁻¹*(-b),by simp only [Function.comp_apply,map_smul,he,mul_smul]⟩

lemma SplitLoop.transverse (D : A.SplitLoop M f) (hp : A.ProtectedRay M t f)
    (ht : 0 < t) (hv : V ≠ 0) (h : Leading k D.delta V)
    (hg : Normalized M D.Q k V (D.B.column + D.C.column) G) :
    A.frame.P V ≠ 0 ∧ ∀ a : ℝ, A.frame.P (D.B.column + D.C.column) ≠ a • A.frame.P V := by
  have hc : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, M.upto (t,D.Q s,x) → A.frame.gain 1 x (D.Q s) ≤ 0 := by
    filter_upwards [(Radius.powers D.pos).eventually hp.centre,D.ray] with s he hr
    rwa [hr]
  obtain ⟨b,hb⟩ := D.parallel h
  refine ⟨hg.nonvertical hc ht hv,?_⟩
  intro a ha
  rw [← hb,smul_smul] at ha
  exact D.fast _ ha

end Study
end System
end STLC3
