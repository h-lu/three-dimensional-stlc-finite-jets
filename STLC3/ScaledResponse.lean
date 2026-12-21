/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialFlight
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

namespace Zoom
variable (Z : S.Zoom w L) {t : ℝ → ℝ} {e : Trial → ℝ}

def response (U : S.Shifted L Φ) (B : BoxTime → Space) (t : ℝ → ℝ)
    (p : Trial × ℝ) :=
  B ((p.1.1,Z.q p.1.1+U.δ p.1),t p.1.1+p.2) - B ((p.1.1,Z.q p.1.1),t p.1.1)

lemma response_an (U : S.Shifted L Φ)
    (hb : AnalyticAt ℝ B ((0,Z.q 0),t 0)) (ht : AnalyticAt ℝ t 0) :
    AnalyticAt ℝ (Z.response U B t) 0 := by
  have hs : AnalyticAt ℝ (fun p : Trial × ℝ => p.1.1) 0 :=
    (analytic_fst _).comp (analytic_fst _)
  have hq := Z.analytic.comp_of_eq hs rfl
  have hτ := ht.comp_of_eq hs rfl
  have hu := U.analytic.comp_of_eq (analytic_fst (0 : Trial × ℝ)) rfl
  exact (hb.comp_of_eq ((hs.prod (hq.fun_add hu)).prod
    (hτ.fun_add (analytic_snd _))) (by simp [U.zero])).fun_sub
      (hb.comp_of_eq ((hs.prod hq).prod hτ) rfl)

lemma response_zero (U : S.Shifted L Φ) (B : BoxTime → Space) (t : ℝ → ℝ) :
    Z.response U B t 0 = 0 := by simp [response,U.zero]

lemma response_base (U : S.Shifted L Φ) (B : BoxTime → Space) (t : ℝ → ℝ) :
    ∀ᶠ s in tiny, Z.response U B t ((s,0),0) = 0 := by
  filter_upwards [U.base] with s hs
  simp [response,hs]

lemma response_eq (U : S.Shifted L Φ) (hf : S.Flight D C i α) (hd : D.Basic)
    (hb : AnalyticAt ℝ B ((0,Z.q 0),t 0)) (hl : Lifts C w L i (t 0) (Z.q 0) B)
    (ht : AnalyticAt ℝ t 0) (ha : ∀ᶠ s in tiny, s^(V.δ w i)*t s = α s)
    (he : Tendsto e trials (𝓝 0)) :
    ∀ᶠ p in trials, X.evolve (corner_cube i) (α p.1 + p.1^(V.δ w i)*e p) (U.state C p) =
      C.write (D.q p.1 + S.shift L p.1 (Z.response U B t (p,e p))) := by
  have hs : Tendsto (@Prod.fst ℝ Knobs) trials (𝓝 0) := tiny_limit.comp tendsto_fst
  have hq := (Z.analytic.continuousAt.tendsto.comp hs).add (trial_zero U.analytic U.zero)
  have hτ := (ht.continuousAt.tendsto.comp hs).add he
  rw [add_zero] at hq hτ
  have hh := (hs.prodMk_nhds hq).prodMk_nhds hτ
  filter_upwards [hh.eventually hl,U.normalized C Z,tendsto_fst.eventually ha,
    tendsto_fst.eventually (Z.depart hf hd hb hl ht rfl ha)] with p h₁ h₂ h₃ h₄
  simp only [Function.comp_apply,world] at h₁ h₂
  rw [h₂,← h₃,← mul_add,← h₁,Z.fits.shift_eq,response,map_sub,h₄,add_sub_cancel]

end Zoom
end Spot
end FastSector

end STLC3
