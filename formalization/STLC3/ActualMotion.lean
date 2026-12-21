/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualLeg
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

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

namespace Record
variable (C : Lens V)

lemma scalar_motion (hj : f.Live j) (L : Space →L[ℝ] ℝ) :
    ArcRate (L ∘ (f.record C j).loc F)
      (fun ρ => (f.leg C j).time * (f.spot C j ρ).eval (L ∘ C.vector (i j))) := by
  refine ⟨fun _ _ => (L.analyticAt _).comp (Sheet.loc_an (state _ _ _ _) _),?_⟩
  intro ρ hρ
  apply along_eq.mpr
  filter_upwards [solves f C j hj hρ] with s hs
  have hh := L.hasFDerivAt.comp _ (Sheet.loc_an hs.state F).differentiableAt.hasFDerivAt
  change fractionDr (L ∘ (f.record C j).loc F) (s,ρ) = _
  rw [fractionDr,hh.fderiv,ContinuousLinearMap.comp_apply,← fractionDr,hs.loc,map_smul]
  rfl

lemma motion (hj : f.Live j)
    (hb : ∀ ρ ∈ Icc (0:ℝ) 1, (f.spot C j ρ).Basic) :
    (f.leg C j).Motion (C.vector (i j)) := by
  refine ⟨?_,?_,hb,scalar_motion C hj Sheet.fst3,scalar_motion C hj Sheet.snd3,
    scalar_motion C hj Sheet.trd3⟩
  · rw [time_eq]
    exact along_pos.mpr ((f.live_pos hj).filter_mono tiny_le)
  rw [time_eq]
  apply infinitesimal.mpr
  have hh := (component f.dur_analytic j).continuousAt.tendsto
  rw [f.dur_zero] at hh
  exact hh.comp tiny_limit

lemma height (f : Family B D F i X univ K) (j : Fin n) (ρ : ℝ) :
    (f.spot C j ρ).z - V.up (fun s => (f.segment j).q (s,ρ)) ≲ₐ (f.spot C j ρ).y := by
  have ht : Tendsto (fun s => ((f.spot C j ρ).q s).2.1) (tiny : Filter ℝ) (𝓝 0) := by
    have he : Tendsto (f.spot C j ρ).q (tiny : Filter ℝ) (𝓝 0) := by
      simp_rw [show (f.spot C j ρ).q = _ from funext (point C f j ρ)]
      exact C.read_limit.comp (limit f j ρ)
    exact (continuous_fst.comp continuous_snd).tendsto _ |>.comp he
  have hv := Scale.vanishing C.tilt.analytic.differentiableAt C.tilt.zero ht
  rw [mag_real,Dominated.abs_right] at hv
  have he : (f.spot C j ρ).z - V.up (fun s => (f.segment j).q (s,ρ)) =
      -along tiny (C.tilt.ζ ∘ fun s => ((f.spot C j ρ).q s).2.1) := by
    apply along_eq.mpr
    filter_upwards with s
    change ((f.spot C j ρ).q s).2.2 - V.Z₁ _ = -(C.tilt.ζ _)
    dsimp only
    rw [point]
    exact (sub_right_comm _ _ _).trans (congrArg (· - _) (sub_self _)|>.trans (zero_sub _))
  rw [he,Dominated.neg_left]
  exact hv

end Record
end Hierarchy.Family

end STLC3
