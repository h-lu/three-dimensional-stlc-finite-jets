/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

lemma left_in : Inside 0 := fixed_inside (left_mem_Icc.mpr zero_le_one)
lemma right_in : Inside 1 := fixed_inside (right_mem_Icc.mpr zero_le_one)

namespace Fast
variable (h : G.Fast e o)
include h

lemma length (i : Fin n) : G.duration i ≪ₐ 1 := by
  apply infinitesimal.mpr
  simpa only [h.short,Function.comp_id] using (h.time i).continuousAt.tendsto.comp tiny_limit

lemma time_pos (i : Fin n) : 0 < G.duration i :=
  along_pos.mpr ((h.positive i).filter_mono tiny_le)

lemma moving (i : Fin n) (hu : Inside u) :
    ∀ᶠ s in tiny, (G.A i).Solves (G.Y (G.l i)) (s,u s) :=
  ((h.solves i).filter_mono tiny_le |>.and hu).mono fun _ hs => hs.1 _ hs.2

lemma limit (i : Fin n) (hu : Inside u) : Tendsto (G.q i u) (tiny : Filter ℝ) (𝓝 0) := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  rw [← h.zero i v hv]
  exact (h.state i v hv).continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht)

lemma coord_limit (i : Fin n) (hu : Inside u) (L : Axis) :
    Tendsto (L ∘ G.q i u) (tiny : Filter ℝ) (𝓝 0) := by
  simpa only [map_zero] using L.continuous.continuousAt.tendsto.comp (h.limit i hu)

lemma coord_small (i : Fin n) (hu : Inside u) (L : Axis) : G.coordAt i u L ≪ₐ 1 :=
  infinitesimal.mpr (h.coord_limit i hu L)

lemma coord_bound (i : Fin n) (hu : Inside u) (L : Axis) : G.coordAt i u L ≲ₐ G.x i u :=
  fixed_row L (h.sector i u hu).2.2

lemma x_ne (i : Fin n) (hu : Inside u) : G.x i u ≠ 0 := (h.sector i u hu).1
lemma y_ne (i : Fin n) (hu : Inside u) : G.y i u ≠ 0 := (h.sector i u hu).2.1

lemma reference : G.Y e 0 ≠ 0 := by
  rw [h.axis.self_of_nhds]
  change G.F.ex ≠ 0
  exact fun he => one_ne_zero (by rw [← G.F.xx,he,map_zero])

lemma dual_bound (i : Fin n) (hu : Inside u) : mag tiny (G.p i u) ≲ₐ 1 := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  exact mag_limit ((h.dual i v hv).continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht))

lemma p_bound (i : Fin n) (hu : Inside u) (v : State) : G.dualAt i u v ≲ₐ 1 :=
  mag_row (h.dual_bound i hu) (mag_const v)

lemma vertical_unit (i : Fin n) (hu : Inside u) : 1 ≲ₐ G.pz i u := by
  obtain ⟨v,hv,ht⟩ := fraction_limit hu
  have hg : AnalyticAt ℝ (fun z => (G.A i).p z G.F.ez) (0,v) :=
    analytic_eval (h.dual i v hv) analyticAt_const
  rw [← Dominated.abs_right,pz,dualAt,← mag_real]
  exact mag_unit (hg.continuousAt.tendsto.comp (tiny_limit.prodMk_nhds ht))
    ((h.vertical i v hv).trans_ne one_ne_zero)

lemma velocity (i : Fin n) (hu : Inside u) (b : κ) (L : Axis) :
    G.fieldAt i u L (G.Y b) ≲ₐ 1 :=
  fixed_row L (mag_limit ((h.field b).continuousAt.tendsto.comp (h.limit i hu)))

lemma slow_velocity (i : Fin n) (hu : Inside u) (hb : G.Y b 0 = 0) (L : Axis) :
    G.fieldAt i u L (G.Y b) ≲ₐ G.x i u :=
  fixed_row L ((Skew.field_bound (h.limit i hu) (h.field b) hb).trans (h.sector i u hu).2.2)

lemma vx_limit (i : Fin n) (hu : Inside u) (b : κ) :
    G.vx i u b - scalar tiny (G.F.X₁ (G.Y b 0)) ≪ₐ 1 := by
  rw [vx,fieldAt,← along_const,← along_sub]
  apply infinitesimal.mpr
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (G.F.X₁.continuous.continuousAt.tendsto.comp ((h.field b).continuousAt.tendsto.comp
      (h.limit i hu))) |> tendsto_zero_iff_norm_tendsto_zero.mpr

lemma fast_velocity (i : Fin n) (hu : Inside u) (hb : G.Y b 0 ≠ 0) : 1 ≲ₐ G.vx i u b := by
  have ht := G.F.X₁.continuous.continuousAt.tendsto.comp
    ((h.field b).continuousAt.tendsto.comp (h.limit i hu))
  rw [← Dominated.abs_right,vx,fieldAt,← mag_real]
  exact mag_unit ht (h.speed b hb)

end Fast
end Transport.FlowWord

end STLC3
