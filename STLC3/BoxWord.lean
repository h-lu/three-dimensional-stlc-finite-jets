/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace GroupWord
variable (G : GroupWord f κ N) (V : View H) {x y : Fin N} {e : κ}

def inBox : FlowWord κ N where
  A x := (f.segment (G.idx x)).convertSheet V.box.χ V.box.ψ 1 1
  l := G.l
  Y d := V.box.field (G.letter d)
  F := F
  ξ := f.common G.r

def time (x : Fin N) (u : ℝ → ℝ) (s : ℝ) := u s * f.dur s (G.idx x)

lemma on (x : Fin N) (hu : Inside u) : f.OnSlot (G.idx x) (G.time x u) :=
  G.fraction_inside x hu

lemma sampled (x : Fin N) (u : ℝ → ℝ) : f.sampleAt (G.idx x) (G.time x u) = G.raw.q x u := rfl

lemma box_q (x : Fin N) (u : ℝ → ℝ) : (G.inBox V).q x u = V.box.χ ∘ G.raw.q x u := rfl

lemma box_τ (x : Fin N) : ((G.inBox V).A x).τ = fun s => f.dur s (G.idx x) :=
  funext fun _ => div_one _

lemma box_state (x : Fin N) (w : ℝ) : AnalyticAt ℝ ((G.inBox V).A x).q (0,w) :=
  V.box.coordinates.toChart.comp_of_eq (f.segment_state _ _) (f.segment_zero _ _)

lemma box_origin (x : Fin N) (w : ℝ) : ((G.inBox V).A x).q (0,w) = 0 := by
  change V.box.χ ((f.segment (G.idx x)).q (0,w)) = _
  rw [f.segment_zero,V.box.χ_zero]

lemma box_dual (x : Fin N) (w : ℝ) : AnalyticAt ℝ ((G.inBox V).A x).p (0,w) :=
  Sheet.dual_analytic (by rw [f.segment_zero]; exact V.box.coordinates)
    (f.segment_state _ _) (f.segment_dual _ _)

lemma box_initial (x : Fin N) (w : ℝ) : ((G.inBox V).A x).p (0,w) = f.covector 0 ∘L
    fderiv ℝ V.box.ψ 0 := by
  simp only [inBox,Sheet.convertSheet,f.segment_initial,f.segment_zero,V.box.χ_zero,one_smul]

lemma box_vertical (x : Fin N) (w : ℝ) :
    ((G.inBox V).A x).p (0,w) F.ez = 1 := by
  rw [G.box_initial,ContinuousLinearMap.comp_apply,V.box.vertical_inverse]
  simp [Frame.ez,covector,Frame.normal]

/-- Both the state equation and the transported adjoint equation, up to
the two endpoints, with the original duration. -/
theorem box_solves (x : Fin N) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ Icc (0:ℝ) 1,
      ((G.inBox V).A x).Solves ((G.inBox V).Y (G.l x)) (s,w) := by
  let j := G.idx x
  let W := V.box.field (i j)
  change ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ Icc (0:ℝ) 1,
    ((f.segment j).convertSheet V.box.χ V.box.ψ 1 1).Solves
      (V.box.field (G.letter (G.l x))) (s,w)
  rw [← G.tag]
  have hc := V.box.coordinates
  have hr := V.box.relates (i j)
  have ht := hc.toChart.continuousAt.tendsto
  rw [V.box.χ_zero] at ht
  have ha : ∀ᶠ q in 𝓝 (0:State), Coordinates V.box.χ V.box.ψ q ∧
      Relates V.box.χ q ((1:ℝ) • X.vertex (i j)) W ∧ AnalyticAt ℝ W (V.box.χ q) := by
    filter_upwards [hc.near,hr.eq.eventually_nhds,
      ht.eventually (V.box.analytic_field (i j)).eventually_analyticAt] with q he hn hw
    rw [one_smul]
    exact ⟨he,⟨he.toChart,hn⟩,hw⟩
  have hh := Tame.tube (b := (0:ℝ)) (P := fun z => (f.segment j).Solves (X.vertex (i j)) z →
    ((f.segment j).convertSheet V.box.χ V.box.ψ 1 1).Solves W z) (K := Icc (0:ℝ) 1)
    isCompact_Icc (by
      intro w _
      have hu := (f.segment_state j w).continuousAt.tendsto
      rw [f.segment_zero] at hu
      filter_upwards [hu.eventually ha] with z ⟨hc,hr,hw⟩ hs
      exact hs.convert_solves hc one_ne_zero hr hw)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,f.segment_solves j (G.live x)]
    with s he hs w hw
  exact he w hw (hs w hw)

end GroupWord
end Hierarchy.Family

end STLC3
