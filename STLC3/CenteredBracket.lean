/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CenteredScale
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


open PlaneWeight
namespace Focus
variable {w : PlaneWeight} {L t : ℕ} {A : Focus C w 0 L}
    {U Z : ℝ × Space → Space} {d e : ℝ → ℝ}


lemma Tracks.bracket (h : A.Tracks i d U) (g : A.Tracks j e Z) :
    ∀ᶠ s in tiny, w.D 0 L s (VectorField.lieBracket ℝ (fun x => U (s,x)) (fun x => Z (s,x)) 0)
      = (d s * e s) • VectorField.lieBracket ℝ (C.vector i) (C.vector j) (A.site (s,0)) := by
  have ht : Tendsto (fun s => (s,(0:Space))) (tiny : Filter ℝ) (𝓝 0) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  have hh := A.site_limit.comp ht
  filter_upwards [ht.eventually h.local_map,ht.eventually g.local_map,
    ht.eventually h.smooth.eventually_analyticAt,ht.eventually g.smooth.eventually_analyticAt,
    hh.eventually (C.vector_an i).eventually_analyticAt,
    hh.eventually (C.vector_an j).eventually_analyticAt] with s hu hz ha hb hi hj
  have he : AnalyticAt ℝ (fun x : Space => (s,x)) 0 := analyticAt_const.prod analyticAt_id
  simp only [Function.comp_apply] at hi hj
  have h₁ := hi.differentiableAt
  have h₂ := hj.differentiableAt
  have hl := hu.lie hz (ha.comp_of_eq he rfl).differentiableAt
    (hb.comp_of_eq he rfl).differentiableAt (h₁.const_smul _) (h₂.const_smul _)
  rw [(A.derivative _ _).fderiv, VectorField.lieBracket_const_smul_left h₁,
    VectorField.lieBracket_const_smul_right h₂,smul_smul] at hl
  exact hl

lemma Tracks.motion (h : A.Tracks i d U) :
    ∀ᶠ s in tiny, w.D 0 L s (U (s,0)) = d s • C.vector i (A.site (s,0)) := by
  have ht : Tendsto (fun s => (s,(0:Space))) (tiny : Filter ℝ) (𝓝 0) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  exact ht.eventually h.push

end Focus
end FastSector

end STLC3
