/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxialControl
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

def eulerP (A : Sheet) (z : Domain) := delta A.p z.1 z

def dpAt (G : FlowWord κ n) (i : Fin n) (u : ℝ → ℝ) (v : State) :=
  along tiny (fun s => eulerP (G.A i) (s,u s) v)

namespace Fast
variable (h : G.Fast e o)
include h

lemma dp_upper (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) (v : State) :
    G.dpAt i (fun _ => w) v ≲ₐ G.dualAt i (fun _ => w) v := by
  have he : G.dpAt i (fun _ => w) v =
      along tiny (radial (viewAt v ∘ G.p i (fun _ => w))) := by
    apply along_eq.mpr
    filter_upwards [h.moving i (fixed_inside hw)] with s hs
    have hd := Sheet.tangent_radial (((viewAt v).analyticAt _).comp hs.dual)
    rw [delta,fderiv_comp _ (viewAt v).differentiableAt hs.dual.differentiableAt,
      (viewAt v).hasFDerivAt.fderiv] at hd
    exact hd
  rw [he]
  exact real_radial (strip_slice ((h.dual_trace v).analytic i _ hw))

lemma dp_estimate (i : Fin n) (hu : Inside u) (v : State) (hm : Solid M)
    (hb : ∀ w ∈ Icc (0:ℝ) 1, G.dualAt i (fun _ => w) v ≲ₐ M) :
    G.dpAt i u v ≲ₐ M := by
  have ha (w) (hw : w ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ (eulerP (G.A i)) (0,w) :=
    analytic_eval (h.dual i w hw).fderiv ((analytic_fst _).prod analyticAt_const)
  exact real_strip (f := viewAt v ∘ eulerP (G.A i))
    (fun w hw => ((viewAt v).analyticAt _).comp (ha w hw)) hm
    (fun w hw => (h.dp_upper i hw v).trans (hb w hw)) hu

lemma dp_bound (i : Fin n) (hu : Inside u) (v : State) : G.dpAt i u v ≲ₐ 1 :=
  h.dp_estimate i hu v ⟨0,by rw [pow_zero]⟩ (fun _ hw => h.p_bound i (fixed_inside hw) v)

lemma dp_control (p : G.Sizes o R S) (he : R * G.charge ≲ₐ S)
    (hc : ∀ i, G.duration i * G.charge ≪ₐ S) (i : Fin n) (hu : Inside u) :
    G.dpAt i u G.F.ex ≲ₐ S/R :=
  h.dp_estimate i hu G.F.ex (Fast.axial_solid p)
    (fun _ hw => h.axial_control p he hc i (fixed_inside hw))

end Fast
end Transport.FlowWord

end STLC3
