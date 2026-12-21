/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledResponse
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

open Hierarchy.Family
variable {Φ Ψ : Knobs → Space} {C₁ : Lens V} {w' : PlaneWeight} {k₀ : Knobs}

open Lens.Model
variable {α : ℝ → ℝ} {β : ℝ} {U : S.Shifted L Φ} {A : C.Model w 0 L i}
    {B : BoxTime → Space}

open Hierarchy.Family
lemma solve_duration {F : Trial × ℝ → ℝ} (h : AnalyticAt ℝ F 0)
    (h₀ : ∀ᶠ u in 𝓝 (0:ℝ), F (0,u) = u)
    (hb : ∀ᶠ s in tiny, F ((s,0),0) = 0) :
    ∃ e : Trial → ℝ, AnalyticAt ℝ e 0 ∧ e 0 = 0 ∧
      (∀ᶠ s in tiny, e (s,0) = 0) ∧ ∀ᶠ p in 𝓝 (0:Trial), F (p,e p) = 0 := by
  obtain ⟨g,hg,hg₀,hf,hr⟩ := implicit_id h h₀
  let e := fun p : Trial => g (p,0)
  have he : AnalyticAt ℝ (fun p : Trial => (p,(0:ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨e,hg.comp_of_eq he rfl,hg₀,?_,he.continuousAt.eventually hf⟩
  have ht : Tendsto (fun s : ℝ => ((s,(0:Knobs)),(0:ℝ))) (tiny : Filter ℝ) (𝓝 0) :=
    (tiny_limit.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hr,hb] with s hs h
  simpa only [h] using! hs

lemma choose_radius {G : Trial × ℝ → Space} {c : ℝ} (hc : c ≠ 0)
    (h : AnalyticAt ℝ G 0) (hb : ∀ᶠ s in tiny, G ((s,0),0) = 0)
    (hh : ∀ᶠ u in 𝓝 (0:ℝ), (G (0,u)).1 = u*c)
    {g : Knobs → ℝ} (hg : AnalyticAt ℝ g 0) (hz : g 0 = 0) (k : ℕ) :
    ∃ e : Trial → ℝ, AnalyticAt ℝ e 0 ∧ e 0 = 0 ∧
      (∀ᶠ s in tiny, e (s,0) = 0) ∧
      ∀ᶠ p in 𝓝 (0:Trial), (G (p,e p)).1 = p.1^k*g p.2 := by
  let F := fun p : Trial × ℝ => ((G p).1 - p.1.1^k*g p.1.2) / c
  have ha : AnalyticAt ℝ F 0 :=
    (((analytic_fst _).comp h).fun_sub
      ((((analytic_fst _).comp (analytic_fst _)).fun_pow _).fun_mul
        (hg.comp_of_eq ((analytic_snd _).comp (analytic_fst _)) rfl))).div
          analyticAt_const hc
  have h₀ : ∀ᶠ u in 𝓝 (0:ℝ), F (0,u) = u := by
    filter_upwards [hh] with u hu
    simp only [F,hu,Prod.snd_zero,hz,mul_zero,sub_zero,mul_div_cancel_right₀ _ hc]
  have hb' : ∀ᶠ s in tiny, F ((s,0),0) = 0 := by
    filter_upwards [hb] with s hs
    simp [F,hs,hz]
  obtain ⟨e,he,hz,hv,hd⟩ := solve_duration ha h₀ hb'
  exact ⟨e,he,hz,hv,hd.mono fun _ hu => sub_eq_zero.mp ((div_eq_zero_iff.mp hu).resolve_right hc)⟩

end Spot
end FastSector

end STLC3
