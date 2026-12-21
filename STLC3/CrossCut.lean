/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CrossBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Crossing
variable {a b t u v x y z T σ : ℝ} {g h p q : ℝ → ℝ} {s : Set ℝ}

open Turn
variable {F : Frame} {p₁ p₂ p₃ : State → ℝ} {π : State → Plane}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →L[ℝ] Plane}
    {U V : E → ℝ} {e : E}

variable {u₀ v₀ w₀ : Plane} {γ : ℝ → Plane} {η : ℝ}

lemma cut_inverse (h : RegularCut γ) (hn : det v₀ (deriv γ 0) ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), side v₀ (γ (g t)) = t) ∧
      ∀ᶠ t in 𝓝[<] (0:ℝ), det v₀ (deriv γ 0) * side v₀ (γ t) < 0 := by
  let f := side v₀ ∘ γ
  have hf : AnalyticAt ℝ f 0 := ((side v₀).analyticAt _).comp h.analytic
  have hz : f 0 = 0 := by simp [f,h.zero]
  have hd : HasDerivAt f (det v₀ (deriv γ 0)) 0 :=
    (side v₀).hasFDerivAt.comp_hasDerivAt _ h.analytic.differentiableAt.hasDerivAt
  obtain ⟨g,hg,hg₀,he,_⟩ := scalar_inverse hf (hd.deriv.trans_ne hn)
  rw [hz] at hg hg₀ he
  refine ⟨g,hg,hg₀,he,?_⟩
  have hl := Traverse.left_pos (hd.const_mul (det v₀ (deriv γ 0))) (mul_self_pos.mpr hn)
  simpa only [hz,mul_zero] using! hl

lemma cut_level (F : Frame) (h : RegularCut γ) (hg : AnalyticAt ℝ g 0) (hg₀ : g 0 = 0)
    (v : Plane) :
    let H := fun x => line F (deriv γ 0) x - side (deriv γ 0) (γ (g (line F v x)))
    Level F H ∧ row F H = side (deriv γ 0) := by
  intro H
  let u := deriv γ 0
  let φ := g ∘ (line F v)
  have ha : AnalyticAt ℝ φ 0 := hg.comp_of_eq ((line F v).analyticAt _) (map_zero _)
  have hz : φ 0 = 0 := by simp [φ,hg₀]
  have hh : AnalyticAt ℝ H 0 := ((line F u).analyticAt _).fun_sub
    (((side u).analyticAt _).comp (h.analytic.comp_of_eq ha hz))
  have hd : HasDerivAt (side u ∘ γ) 0 (φ 0) := by
    rw [hz]
    nth_rw 1 [← det_self (deriv γ 0)]
    exact (side u).hasFDerivAt.comp_hasDerivAt _ h.analytic.differentiableAt.hasDerivAt
  have he : fderiv ℝ H 0 = line F u := by
    have hl := (line F u).hasFDerivAt (x := (0:State))
    have hr := hd.hasFDerivAt.comp (0:State) ha.differentiableAt.hasFDerivAt
    exact (hl.sub hr).fderiv.trans (by simp)
  refine ⟨⟨hh,?_,?_⟩,?_⟩
  · simp [H,h.zero,hg₀]
  · rw [he]
    simp [line]
  rw [row,he]
  ext x
  simp [line,u]

/-- Straighten the slit by solving for its line parameter. On the
unused extension, the transverse coordinate has a fixed sign. -/
theorem slit (F : Frame) (h : RegularCut γ) (hn : det v₀ (deriv γ 0) ≠ 0)
    (hη : 0 < η) :
    ∃ q : State → ℝ, Level F q ∧ wedge F (line F v₀) q ≠ 0 ∧
      ∀ᶠ x in 𝓝 (0:State), q x = 0 → (∀ r ∈ Icc 0 η, F.P x ≠ γ r) →
        det v₀ (deriv γ 0) * line F v₀ x < 0 := by
  obtain ⟨g,hg,hg₀,he,hl⟩ := cut_inverse h hn
  obtain ⟨hq,hr⟩ := cut_level F h hg hg₀ v₀
  refine ⟨_,hq,?_,?_⟩
  · rw [wedge_line,hr,side_eq,det_swap,neg_neg]
    exact hn
  have ht : Tendsto (line F v₀) (𝓝 0) (𝓝 0) := by
    simpa using (line F v₀).continuous.tendsto 0
  have hu := hg.continuousAt.tendsto
  rw [hg₀] at hu
  rw [eventually_nhdsWithin_iff] at hl
  filter_upwards [ht.eventually he,ht.eventually (hu.eventually_le_const hη),
    ht.eventually (hu.eventually hl)] with x he hh hl hx hc
  let r := g (line F v₀ x)
  have hp : F.P x = γ r := by
    apply sub_eq_zero.mp
    apply side_pair hn
    · rw [map_sub,sub_eq_zero]
      exact he.symm
    rw [map_sub]
    exact hx
  have hh' : r < 0 := lt_of_not_ge fun h₀ => hc r ⟨h₀,hh⟩ hp
  simpa only [he] using hl hh'

end Crossing
end STLC3
