/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassageLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

open PolynomialFlow Lens.Model
variable {w : PlaneWeight} {L : ℕ} {J : Individual C i}
    {A : C.Model w 0 L i} {B : BoxTime → Space} {P₀ : FastSector.Pattern C}
    {q : ℝ → Space} {γ : ℝ → ℝ} {u₀ t : ℝ}

namespace Lens.Model.Carries
variable {Φ : ℝ → Space → Space}

lemma hit (h : A.Carries Φ (q 0) t B) (hq : AnalyticAt ℝ q 0) (hg : AnalyticAt ℝ γ 0)
    (hu : u₀ ≠ 0) (he : ∀ s, (Φ (t+s) (q 0)).2.1 = γ 0 + s*u₀) :
    ∃ d : ℝ → ℝ, AnalyticAt ℝ d 0 ∧ d 0 = t ∧
      ∀ᶠ s in tiny, (B ((s,q s),d s)).2.1 = γ s := by
  let p := fun y : ℝ × ℝ => ((y.1,q y.1),t+y.2)
  let f := fun y : ℝ × ℝ => ((B (p y)).2.1 - γ y.1) / u₀
  have hp : AnalyticAt ℝ p 0 := ((analytic_fst _).prod
    (hq.comp_of_eq (analytic_fst _) rfl)).prod (analyticAt_const.fun_add (analytic_snd _))
  have hz : p 0 = ((0,q 0),t) := by simp [p]
  have ha := h.smooth.comp_of_eq hp hz
  have hf : AnalyticAt ℝ f 0 :=
    (((analytic_fst _).comp ((analytic_snd _).comp ha)).fun_sub
      (hg.comp_of_eq (analytic_fst _) rfl)).div analyticAt_const hu
  have ht : Tendsto (fun s => (q 0,t+s)) (𝓝 0) (𝓝 (q 0,t)) :=
    tendsto_const_nhds.prodMk_nhds (by simpa using! (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_add t)
  have hr : ∀ᶠ s in 𝓝 (0:ℝ), f (0,s) = s := by
    filter_upwards [ht.eventually h.face] with s hs
    dsimp only [f,p]
    rw [hs,he,add_sub_cancel_left,mul_div_cancel_right₀ _ hu]
  obtain ⟨d,hd,hz',hd',_⟩ := Hierarchy.Family.MatchEnd.root hf hr
  refine ⟨fun s => t+d s,analyticAt_const.fun_add hd,by simp [hz'],?_⟩
  filter_upwards [tiny_limit.eventually hd'] with s hs
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hs).resolve_right hu)

end Lens.Model.Carries

end FastSector

end STLC3
