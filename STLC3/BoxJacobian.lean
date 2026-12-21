/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallBox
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
variable {T : Gauge κ} {B : Set κ}

namespace Fast
variable (h : G.Fast e o)
include h

lemma field_trace (b : κ) (L : Axis) : Matched (fun i => L ∘ G.Y b ∘ (G.A i).q) := by
  refine ⟨fun i w hw => (L.analyticAt _).comp
    ((h.field b).comp_of_eq (h.state i w hw) (h.zero i w hw)),?_⟩
  intro i j he
  exact ((h.linked i j he).filter_mono tiny_le).mono fun _ hs => congrArg (L ∘ G.Y b) hs.1

lemma field_rate (i : Fin n) (hu : Inside u) (b : κ) :
    ∀ᶠ s in tiny, ∀ L : Axis, fractionDr (L ∘ G.Y b ∘ (G.A i).q) (s,u s) =
      (G.A i).τ s * L (fderiv ℝ (G.Y b) (G.q i u s) (G.value i u (G.Y (G.l i)) s)) := by
  filter_upwards [h.moving i hu,(h.limit i hu).eventually (h.field b).eventually_analyticAt]
    with s hs hb L
  change AnalyticAt ℝ (G.Y b) ((G.A i).q (s,u s)) at hb
  have ha := (hb.comp hs.state).differentiableAt
  rw [fractionDr,fderiv_comp _ L.differentiableAt ha,L.hasFDerivAt.fderiv,
    fderiv_comp _ hb.differentiableAt hs.state.differentiableAt,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hs.ode.self_of_nhds,
    map_smul,map_smul,smul_eq_mul]
  rfl

end Fast

namespace LocalBox
variable (h : G.LocalBox T o)
include h

lemma sample_value (i : Fin n) (hu : Inside u) (b : κ) :
    mag tiny (fun s => (T.sample G i u b s).v) ≲ₐ 1 := by
  have he : (fun s => (T.sample G i u b s).v) =ᶠ[tiny]
      (fun s => T.clock b s • G.F.stretch T.U T.V s (G.value i u (G.Y b) s)) :=
    (h.field_value i hu b 0).mono fun _ hs => by simpa only [pow_zero,one_mul,ad_zero] using! hs
  rw [mag_eq he]
  apply G.F.vector_bound <;>
    simp only [map_smul,smul_eq_mul,Frame.stretch_x,Frame.stretch_y,Frame.stretch_z,
      along_mul,along_div,h.up,h.vp,h.clock,← mul_div_assoc]
  · exact (h.speed_x i hu b).ratio_bound h.upos.ne'
  · rw [h.vscale]
    exact (h.side_speed i hu (h.order b).components.1).ratio_bound h.lateral.pos.ne'
  rw [h.vscale]
  exact (h.side_speed i hu (h.order b).components.2).ratio_bound h.lateral.pos.ne'

lemma acceleration (i : Fin n) (hu : Inside u) (b : κ) :
    mag tiny (fun s => (T.clock b s * T.clock (G.l i) s) • G.F.stretch T.U T.V s
      (fderiv ℝ (G.Y b) (G.q i u s) (G.value i u (G.Y (G.l i)) s))) ≲ₐ 1 := by
  have he := mag_eval (h.derivative i hu b 0) (h.sample_value i hu (G.l i))
  have hh : (fun s => (T.probe G i u b 0 s).D (T.probe G i u (G.l i) 0 s).v) =ᶠ[tiny]
      (fun s => (T.clock b s * T.clock (G.l i) s) • G.F.stretch T.U T.V s
        (fderiv ℝ (G.Y b) (G.q i u s) (G.value i u (G.Y (G.l i)) s))) := by
    filter_upwards [h.field_slope i hu b 0,h.field_value i hu (G.l i) 0] with s hd hv
    rw [hd,hv]
    simp only [pow_zero,one_mul,ad_zero,map_smul,ContinuousLinearEquiv.symm_apply_apply,smul_smul]
  rw [← mag_eq hh]
  exact he

end LocalBox
end Transport.FlowWord

end STLC3
