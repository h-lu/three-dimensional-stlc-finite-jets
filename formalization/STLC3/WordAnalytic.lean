/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordTrajectory
public import STLC3.Average
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma factor_state {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : E × H → G} (hf : AnalyticAt ℝ f 0) :
    ∃ J : E × H × H → H →L[ℝ] G, AnalyticAt ℝ J 0 ∧
      J 0 = fderiv ℝ (fun a : H => f (0,a)) 0 ∧
      ∀ᶠ p in 𝓝 (0 : E × H × H),
        f (p.1,p.2.1) - f (p.1,p.2.2) = J p (p.2.1 - p.2.2) := by
  obtain ⟨D, ha, hd, he⟩ := Average.factor hf
  let A := fun p : E × H × H => ((p.1,p.2.1), (p.1,p.2.2))
  let L := ContinuousLinearMap.inr ℝ E H
  let C := (ContinuousLinearMap.compL ℝ H (E × H) G).flip L
  have hA : AnalyticAt ℝ A 0 :=
    ((analytic_fst _).prod ((analytic_fst _).comp (analytic_snd _))).prod
      ((analytic_fst _).prod ((analytic_snd _).comp (analytic_snd _)))
  refine ⟨fun p => (D (A p)).comp L, (C.analyticAt _).comp
    (ha.comp (f := A) hA), ?_, ?_⟩
  · change (D 0).comp L = _
    rw [hd]
    exact ((show HasFDerivAt f (fderiv ℝ f 0) (L 0) by
      rw [map_zero]; exact hf.differentiableAt.hasFDerivAt).comp 0 L.hasFDerivAt).fderiv.symm
  · filter_upwards [hA.continuousAt.tendsto.eventually he] with p hp
    have he' : (A p).1 - (A p).2 = L (p.2.1 - p.2.2) := by
      simp only [A, Prod.mk_sub_mk, sub_self]; rfl
    rw [he'] at hp
    exact hp

namespace System

variable {m : ℕ} (X : System m) {w : Word m E} {x : E}

lemma run_initial (hw : w.Based x) : ∀ᶠ a in 𝓝 (0 : State), X.run w x a = a := by
  induction w with
  | nil => exact Eventually.of_forall (fun _ => rfl)
  | cons j w ih =>
    obtain ⟨⟨_, ht⟩, hl⟩ := Word.based_cons.mp hw
    filter_upwards [X.evolve_zero_time, ih hl] with a ha hh
    rw [run_cons, ht, ha (corner_cube j.1), hh]

lemma run_zero (hw : w.Based x) : X.run w x 0 = 0 := (X.run_initial hw).self_of_nhds

lemma run_comp_analytic {y : H} {b : H → E} {a : H → State}
    (hw : w.Based (b y)) (hb : AnalyticAt ℝ b y) (ha : AnalyticAt ℝ a y) (ha₀ : a y = 0) :
    AnalyticAt ℝ (fun z => X.run w (b z) (a z)) y := by
  induction w generalizing a with
  | nil => exact ha
  | cons j w ih =>
    obtain ⟨⟨ht, ht₀⟩, hl⟩ := Word.based_cons.mp hw
    exact ih (a := fun z => X.evolve (corner_cube j.1) (j.2 (b z)) (a z)) hl
      (X.evolve_comp_analytic _ (ht.comp hb) ha ht₀ ha₀) (by simp [ht₀, ha₀])

lemma run_analytic (hw : w.Based x) :
    AnalyticAt ℝ (fun p : E × State => X.run w p.1 p.2) (x,0) :=
  X.run_comp_analytic (b := Prod.fst) (a := Prod.snd) hw (analytic_fst _) (analytic_snd _) rfl

lemma run0_analytic (hw : w.Based x) : AnalyticAt ℝ (fun y => X.run w y 0) x :=
  X.run_comp_analytic (b := id) (a := fun _ => 0) hw analyticAt_id analyticAt_const rfl

/-- The word can be reversed analytically. No positivity statement is
asserted for that reversal. -/
theorem run_inverse (hw : w.Based x) :
    ∀ᶠ p in 𝓝 (x,(0 : State)), X.run w.inv p.1 (X.run w p.1 p.2) = p.2 := by
  induction w with
  | nil => exact Eventually.of_forall (fun _ => rfl)
  | cons j w ih =>
    obtain ⟨⟨ht, ht₀⟩, hl⟩ := Word.based_cons.mp hw
    let A := fun p : E × State => (j.2 p.1, p.2)
    have hA : Tendsto A (𝓝 (x,0)) (𝓝 0) := by
      have ha : ContinuousAt A (x,0) := (ht.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
      have he : A (x,0) = 0 := Prod.ext ht₀ rfl
      exact he ▸ ha.tendsto
    have hB := ((X.evolve_tendsto (corner_cube j.1)).comp hA)
    have ht' : Tendsto (fun p : E × State => (p.1, X.evolve (corner_cube j.1) (j.2 p.1) p.2))
        (𝓝 (x,0)) (𝓝 (x,0)) := continuousAt_fst.tendsto.prodMk_nhds hB
    filter_upwards [ht'.eventually (ih hl), hA.eventually (X.evolve_inverse (corner_cube j.1))]
      with p h h'
    rw [Word.inv_cons, run_append, X.run_cons j, h]
    exact h'

theorem run_factor (hw : w.Based 0) :
    ∃ J : E × State × State → State →L[ℝ] State, AnalyticAt ℝ J 0 ∧
      J 0 = ContinuousLinearMap.id ℝ State ∧
      ∀ᶠ p in 𝓝 (0 : E × State × State),
        X.run w p.1 p.2.1 - X.run w p.1 p.2.2 = J p (p.2.1 - p.2.2) := by
  obtain ⟨J, hJ, hJ₀, he⟩ := factor_state (X.run_analytic hw)
  have hd : HasFDerivAt (fun a => X.run w 0 a) (ContinuousLinearMap.id ℝ State) 0 :=
    (hasFDerivAt_id _).congr_of_eventuallyEq (X.run_initial hw)
  exact ⟨J, hJ, hJ₀.trans hd.fderiv, he⟩

end System
end STLC3
