/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordComparison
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

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

open FastSector.PolynomialFlow MatchEnd
variable {J : Individual C (i x)} {J' : Individual C (i z)}
    {R₀ : (f.spot C x 1).Extension L J} {R₁ : (f.spot C z 0).Extension L J'}
    {U : (f.spot C z 0).Shifted L R₀.down} {T₀ : f.Target C z L}

namespace MatchEnd.Solution
variable (E : Solution (residual R₀ R₁ U T₀) (heightPart R₀ R₁))
    (A : f.Revision x z L (R₀.opening.state C) (U.state C))

lemma feasible (he : x < z) (hx : f.Live x) (hz : f.Live z) :
    ∀ᶠ s in tiny, ∀ᶠ v in 𝓝 (0:ℝ), ∀ k, 0 ≤ E.word A (s,v) k := by
  have ht : Tendsto (fun s : ℝ => (s,(0:ℝ))) tiny (𝓝 0) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  filter_upwards [(E.word_live A hx hz).curry,E.word_base A he,
    ht.eventually (E.word_an A).eventually_analyticAt,f.live_iff.filter_mono tiny_le]
    with s hd hs ha hl
  refine eventually_all.mpr fun j => ?_
  by_cases hj : f.Live j
  · have hc : ContinuousAt (fun v => E.word A (s,v) j) (0:ℝ) :=
      (component ha j).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    exact hc.tendsto.eventually_const_le (by rw [hs]; exact (hl _).mp hj)
  exact hd.mono fun _ h => (h j hj).ge

lemma compare (H₀ : f.Scene b α μ R k) (he : x < z) (hx : f.Live x) (hz : f.Live z) :
    ∀ᶠ s in tiny, ∀ᶠ v in 𝓝 (0:ℝ), 0 ≤ f.excess b s (E.word A (s,v)) := by
  have ht := (E.word_an A).continuousAt.tendsto
  rw [E.word_zero] at ht
  have hv : Tendsto (fun p : Free => ∑ j, E.word A p j) variations (𝓝 0) := by
    have hc : Continuous (fun t : Times n => ∑ j, t j) := by fun_prop
    simpa using! (hc.tendsto 0).comp (ht.mono_left variations_le)
  filter_upwards [H₀.compare,E.feasible A he hx hz,
    (hv.eventually_le_const H₀.stage.left.pos).curry] with s hs hp hv'
  filter_upwards [hp,hv'] with v hr hh
  exact hs _ hr hh

end MatchEnd.Solution

end Hierarchy.Family

end STLC3
