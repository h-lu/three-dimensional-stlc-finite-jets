/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrameBounds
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

def viewAt (v : State) : Axis →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v

lemma direction {x : State} {E : Field} {F : Frame}
    (he : E =ᶠ[𝓝 x] (fun _ => F.ex)) (W : Field) (k : ℕ) :
    fderiv ℝ (ad E W k) x F.ex = ad E W (k+1) x := by
  rw [ad_apply,he.eq_of_nhds,he.fderiv_eq,fderiv_fun_const,Pi.zero_apply,
    _root_.zero_apply,sub_zero]

lemma pay_coords (G : FlowWord κ n) (i : Fin n) (u : ℝ → ℝ) (W : Field) :
    G.pay i u W = G.fieldAt i u G.F.X₁ W * G.px i u +
    G.fieldAt i u G.F.Y₁ W * G.py i u + G.fieldAt i u G.F.Z W * G.pz i u :=
  along_eq.mpr (Eventually.of_forall fun _ => G.F.row_eq _ _)

namespace Fast
variable (h : G.Fast e o)
include h

lemma dual_trace (v : State) : Matched (fun i => viewAt v ∘ (G.A i).p) := by
  refine ⟨fun i w hw => ((viewAt v).analyticAt _).comp (h.dual i w hw),?_⟩
  intro i j he
  exact ((h.linked i j he).filter_mono tiny_le).mono fun _ hs => congrArg (viewAt v) hs.2

lemma px_rate (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    along tiny (fun s => fractionDr (viewAt G.F.ex ∘ (G.A i).p) (s,w)) =
      -(G.duration i * G.pay i (fun _ => w) (ad (G.Y e) (G.Y (G.l i)) 1)) := by
  apply along_eq.mpr
  filter_upwards [h.moving i (fixed_inside hw),
    (h.limit i (fixed_inside hw)).eventually h.axis.eventuallyEq_nhds] with s hs ht
  rw [fractionDr,fderiv_comp _ (viewAt G.F.ex).differentiableAt hs.dual.differentiableAt,
    (viewAt G.F.ex).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,
    hs.adj.self_of_nhds,map_smul]
  have hd := direction ht (G.Y (G.l i)) 0
  rw [ad_zero] at hd
  change (G.A i).τ s * (-(G.p i (fun _ => w) s
    (fderiv ℝ (G.Y (G.l i)) (G.q i (fun _ => w) s) G.F.ex))) =
      -((G.A i).τ s * G.p i (fun _ => w) s
        (ad (G.Y e) (G.Y (G.l i)) (0+1) (G.q i (fun _ => w) s)))
  rw [hd,mul_neg]

lemma px_cost (ha : G.l a = e) : G.px a 0 ≲ₐ G.charge := by
  have he : G.pay a 0 (G.Y (G.l a)) = G.px a 0 := by
    rw [ha]
    exact along_eq.mpr (((h.limit a left_in).eventually h.axis).mono fun _ hs =>
      congrArg (G.p a 0 _) hs)
  rw [← he]
  exact h.cost a 0 left_in

lemma analytic_reading (hw : AnalyticAt ℝ W 0) (i : Fin n) (hu : Inside u) (L : Axis) :
    G.fieldAt i u L W ≲ₐ 1 :=
  fixed_row _ (mag_limit (hw.continuousAt.tendsto.comp (h.limit i hu)))

end Fast
end Transport.FlowWord

end STLC3
