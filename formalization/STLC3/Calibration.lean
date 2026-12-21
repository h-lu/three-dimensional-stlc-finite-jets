/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FaceDegree
public import STLC3.ODEParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Taylor
variable {f g : Space → ℝ} {k : ℕ} {c : ℝ}

/-- Translation of the height coordinate by a function of the transverse coordinate. -/
structure Tilt where
  ζ : ℝ → ℝ
  analytic : AnalyticAt ℝ ζ 0
  zero : ζ 0 = 0

namespace Tilt
variable (T : Tilt)

def sectionAt (p : ℝ × ℝ) : Space := (p.1,p.2,T.ζ p.2)
def corrected (f g : Space → ℝ) (p : ℝ × ℝ) :=
  g (T.sectionAt p) - deriv T.ζ p.2 * f (T.sectionAt p)

def Removes (f g : Space → ℝ) (k : ℕ) :=
  ∀ᶠ y in 𝓝 0, Taylor.row (T.corrected f g) k y = 0

lemma slice {u : Space → ℝ} (hu : AnalyticAt ℝ u 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), AnalyticAt ℝ (fun x => u (x,p)) 0 := by
  have ht : Tendsto (fun p : ℝ × ℝ => ((0:ℝ),p)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hu.eventually_analyticAt] with p hp
  exact hp.comp (f := fun x => (x,p)) (analyticAt_id.prod analyticAt_const)

theorem calibrate (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hc : c ≠ 0) (hl : Leading k (fun x => f (x,0)) c) :
    ∃ T : Tilt, T.Removes f g k := by
  have hn : Taylor.row f k 0 ≠ 0 := (leading_term hl).trans_ne hc
  let U := fun p : ℝ × ℝ => Taylor.row g k p / Taylor.row f k p
  have ha : AnalyticAt ℝ U 0 := (row_analytic hg k).fun_div (row_analytic hf k) hn
  obtain ⟨R,hR,hz,hd⟩ := LocalODE.parameters
    (b := (0:ℝ)) (G := fun z : ℝ × ℝ × ℝ => U z.2) (ha.comp_of_eq (analytic_snd _) rfl)
  let ζ := fun y => R (0,y)
  have ht : AnalyticAt ℝ (fun y : ℝ => ((0:ℝ),y)) 0 := analyticAt_const.prod analyticAt_id
  have hζ : AnalyticAt ℝ ζ 0 := hR.comp ht
  let T : Tilt := ⟨ζ,hζ,hz.self_of_nhds⟩
  have hu : Tendsto (fun y => (y,ζ y)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (by simpa only [show ζ 0 = 0 from T.zero] using hζ.continuousAt.tendsto)
  refine ⟨T,?_⟩
  unfold Removes
  filter_upwards [ht.continuousAt.eventually hd,hu.eventually (slice hf),hu.eventually (slice hg),
    hu.eventually ((row_analytic hf k).continuousAt.eventually (eventually_ne_nhds hn))]
    with y hy hfy hgy hn'
  have he : deriv ζ y = U (y,ζ y) := hy.deriv
  change term (fun x => g (x,y,ζ y) - deriv ζ y * f (x,y,ζ y)) k = 0
  rw [term_sub hgy hfy,he]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn').symm

end Tilt
end FastSector

end STLC3
