/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

namespace Drawn
variable (H : Drawn f G r)


lemma chart_near (x : Fin N) :
    ∀ᶠ z in 𝓝 (0:State), Relates H.χ z (X.vertex (i (H.idx x))) (G.Y (G.l x)) := by
  filter_upwards [H.coordinates.toChart.eventually_analyticAt,(H.chart x).eq.eventually_nhds]
    with z ha hb
  exact ⟨ha,hb⟩

lemma chart_ad (x y : Fin N) (k : ℕ) :
    ∀ᶠ s in tiny, (G.A x).payment (ad (G.Y (G.l x)) (G.Y (G.l y)) k) (s,1) =
      (H.left x).p s (ad (X.vertex (i (H.idx x))) (X.vertex (i (H.idx y))) k
        ((H.left x).q s)) := by
  have ht := (H.left x).q_limit.mono_left tiny_le
  have hu := H.coordinates.toChart.continuousAt.tendsto.comp ht
  rw [H.zero] at hu
  have hv (z : Fin N) : AnalyticAt ℝ (X.vertex (i (H.idx z))) 0 := X.velocity_analytic _
  filter_upwards [ht.eventually H.coordinates.near,ht.eventually (H.chart_near x),
    ht.eventually (H.chart_near y),ht.eventually (hv x).eventually_analyticAt,
    ht.eventually (hv y).eventually_analyticAt,
    hu.eventually (H.field (G.l x)).eventually_analyticAt,
    hu.eventually (H.field (G.l y)).eventually_analyticAt] with s hc hx hy hv hw hh hj
  have hr := ad_related hv hw hh hj hx hy k
  simp only [H.state,Sheet.convertSheet,Sheet.payment,f.last_state,f.last_dual,one_smul]
  exact hc.pair hr _

lemma bracket (he : x.val+1 = y.val) :
    G.bracket x y = along tiny G.c * (along tiny (G.d (G.l x)) * along tiny (G.d (G.l y))) *
      along tiny (fun s => f.skew s (H.idx x) (H.idx y)) := by
  have hq : Tendsto (fun s => (G.A x).q (s,1)) (tiny : Filter ℝ) (𝓝 0) := by
    have hh := H.coordinates.toChart.continuousAt.tendsto.comp
      ((H.left x).q_limit.mono_left tiny_le)
    rw [H.zero] at hh
    simp only [H.state,Sheet.convertSheet,f.last_state]
    exact hh
  rw [Portion.bracket,Site.pair,← along_mul,← along_mul,← along_mul,along_eq]
  filter_upwards [H.at_switch he,H.chart_ad x y 1,((H.neighbors he).skew_eq).filter_mono tiny_le,
    hq.eventually (H.field (G.l x)).eventually_analyticAt,
    hq.eventually (H.field (G.l y)).eventually_analyticAt] with s hs ha hb hx hy
  have hu := Sheet.linear_ad (A := G.A x) (z := (s,1)) hx hy (G.L s) (G.c s)
    (G.d (G.l x) s) (G.d (G.l x) s) (G.d (G.l y) s) 1
  rw [pow_one,ha] at hu
  rw [hb]
  change ((G.site x 1).B s).pair (G.active x 1 s)
    (jet (Transport.units (G.L s) (G.d (G.l y) s) (G.Y (G.l y))) (G.state y (s,0))) = _
  rw [← hs]
  exact hu

end Drawn
end Hierarchy.Family
end STLC3
