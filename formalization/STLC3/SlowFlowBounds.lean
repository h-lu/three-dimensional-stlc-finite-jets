/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowMotionData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

namespace Slow
variable (h : G.Slow a)
include h

lemma length (i : Fin n) : along tiny (G.A i).τ ≪ₐ 1 := by
  apply infinitesimal.mpr
  simpa only [h.short,Function.comp_id] using (h.time i).continuousAt.tendsto.comp tiny_limit

lemma log (i : Fin n) (w : ℝ) :
    along tiny (fun s => logRate (G.A i).τ (s,w) s) ≲ₐ 1 := by
  obtain ⟨_,_,he⟩ := radial_ratio (h.time i) (h.short i) (h.duration i)
  exact tiny_bound he

lemma moving (i : Fin n) (hu : Inside u) :
    ∀ᶠ s in tiny, (G.A i).Solves (G.Y (G.l i)) (s,u s) :=
  ((h.solves i).filter_mono tiny_le |>.and hu).mono fun _ hs => hs.1 _ hs.2

lemma limit (i : Fin n) (hu : Inside u) : Tendsto (G.q i u) (tiny : Filter ℝ) (𝓝 0) := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  rw [← h.zero i v hv]
  exact (h.state i v hv).continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht)

lemma dual_bound (i : Fin n) (hu : Inside u) : mag tiny (G.p i u) ≲ₐ 1 := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  exact mag_limit ((h.dual i v hv).continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht))

lemma dual_d (i : Fin n) (hu : Inside u) :
    mag tiny (fun s => delta (G.A i).p s (s,u s)) ≲ₐ 1 := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  have hg : AnalyticAt ℝ (fun z => delta (G.A i).p z.1 z) (0,v) :=
    analytic_eval (h.dual i v hv).fderiv ((analytic_fst _).prod analyticAt_const)
  exact mag_limit (hg.continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht))

lemma vertical_unit (i : Fin n) (hu : Inside u) :
    1 ≲ₐ along tiny (fun s => G.p i u s (G.F.point 0 1)) := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  have hg : AnalyticAt ℝ (fun z => (G.A i).p z (G.F.point 0 1)) (0,v) :=
    analytic_eval (h.dual i v hv) analyticAt_const
  rw [← Dominated.abs_right,← mag_real]
  exact mag_unit (hg.continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht)) (h.vertical i v hv)

lemma charge_bound (i : Fin n) (hu : Inside u) :
    G.pay i u (G.Y (G.l i)) ≲ₐ G.charge ∧ G.pJ i u ≲ₐ G.charge := by
  have he := ((h.solves i).filter_mono tiny_le |>.and hu).mono fun s hs =>
    Sheet.full_segment hs.1 hs.2 s
  have hp : G.pay i u (G.Y (G.l i)) = G.pay i 1 (G.Y (G.l i)) :=
    along_eq.mpr (he.mono fun _ e => e.1)
  have hj : G.pJ i u = G.pJ i 1 +
      (along tiny u - 1)*along tiny (radial (G.A i).τ)*G.pay i 1 (G.Y (G.l i)) :=
    along_eq.mpr (he.mono fun _ e => e.2)
  rw [hp,hj]
  have hu' : along tiny u ≲ₐ 1 := (below (along_nn.mpr (hu.mono fun _ e => e.1))
    (along_le.mpr (hu.mono fun _ e => e.2)))
  have ht := mag_radial (h.time i)
  rw [mag_real,mag_real,Dominated.abs_left,Dominated.abs_right] at ht
  exact ⟨h.cost i,(h.tangent i).add (((hu'.sub (same _)).mul_bound
    (ht.trans (h.length i).weak)).unit_mul (h.cost i))⟩

lemma column (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    G.J i (fun _ => w) =ᶠ[tiny] radial (G.q i (fun _ => w)) :=
  (h.moving i (fixed_inside hw)).mono fun _ hs => Sheet.tangent_radial hs.state

end Slow
end FlowWord
end Transport
end STLC3
