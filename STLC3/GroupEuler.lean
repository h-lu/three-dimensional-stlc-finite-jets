/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupHeight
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

namespace Fast
variable (h : G.Fast e o)
include h

lemma column_eq (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) (L : Axis) :
    G.columnAt i (fun _ => w) L = along tiny (radial (L ∘ G.q i (fun _ => w))) := by
  apply along_eq.mpr
  filter_upwards [h.moving i (fixed_inside hw)] with s hs
  have hg := (L.analyticAt _).comp hs.state
  have hd := Sheet.tangent_radial hg
  rw [delta,fderiv_comp _ L.differentiableAt hs.state.differentiableAt,
    L.hasFDerivAt.fderiv] at hd
  exact hd

lemma column_upper (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) (L : Axis) :
    G.columnAt i (fun _ => w) L ≲ₐ G.coordAt i (fun _ => w) L := by
  rw [h.column_eq i hw]
  exact real_radial (h.slice i hw L)

lemma column_lower (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) (L : Axis) :
    G.coordAt i (fun _ => w) L ≲ₐ G.columnAt i (fun _ => w) L := by
  rw [h.column_eq i hw]
  exact real_euler (h.slice i hw L) (by change L ((G.A i).q (0,w)) = _; rw [h.zero i w hw,map_zero])

lemma column_bound (i : Fin n) (hu : Inside u) (L : Axis) (hm : Solid M)
    (hb : ∀ w ∈ Icc (0:ℝ) 1, G.coordAt i (fun _ => w) L ≲ₐ M) :
    G.columnAt i u L ≲ₐ M :=
  real_strip (f := L ∘ (G.A i).tangentAt)
    (fun w hw => (L.analyticAt _).comp (Sheet.tangent_analytic (h.state i w hw)))
    hm (fun w hw => (h.column_upper i hw L).trans (hb w hw)) hu

lemma columns_at (L : Axis) (hw : w ∈ Icc (0:ℝ) 1)
    (he : G.coordAt i (fun _ => w) L - G.coordAt a 0 L ≪ₐ M) :
    G.columnAt i (fun _ => w) L - G.columnAt a 0 L ≪ₐ M := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  let f := L ∘ G.q i (fun _ => w)
  let g := L ∘ G.q a (fun _ => 0)
  have hf : AnalyticAt ℝ f 0 := h.slice i hw L
  have hg : AnalyticAt ℝ g 0 := h.slice a hz L
  have eq : radial f - radial g =ᶠ[tiny] radial (fun t => f t - g t) := by
    filter_upwards [tiny_limit.eventually hf.eventually_analyticAt,
      tiny_limit.eventually hg.eventually_analyticAt] with t ha hb
    rw [Pi.sub_apply,radial,radial,radial,← smul_sub]
    exact congrArg (t • ·) (ha.differentiableAt.hasDerivAt.sub hb.differentiableAt.hasDerivAt).deriv.symm
  rw [h.column_eq i hw,show (0:ℝ → ℝ) = (fun _ => 0) from rfl,h.column_eq a hz]
  have hd : along tiny (radial f) - along tiny (radial g) = along tiny (radial (fun t => f t - g t)) :=
    along_eq.mpr eq
  rw [hd]
  exact (real_radial (hf.fun_sub hg)).faint he

lemma columns (L : Axis) (hm : Solid M)
    (he : ∀ w ∈ Icc (0:ℝ) 1, G.coordAt i (fun _ => w) L - G.coordAt a 0 L ≪ₐ M)
    (hu : Inside u) : G.columnAt i u L - G.columnAt a 0 L ≪ₐ M := by
  let f := fun z : Domain => L ((G.A i).tangentAt z) - L ((G.A a).tangentAt (z.1,0))
  have ha := Sheet.tangent_analytic (h.state a _ (left_mem_Icc.mpr zero_le_one))
  have hh (w) (hw : w ∈ Icc (0:ℝ) 1) : AnalyticAt ℝ f (0,w) :=
    ((L.analyticAt _).comp (Sheet.tangent_analytic (h.state i _ hw))).fun_sub
      ((L.analyticAt _).comp (ha.comp_of_eq ((analytic_fst _).prod analyticAt_const) rfl))
  exact real_strip_small hh hm (fun w hw => h.columns_at L hw (he w hw)) hu

end Fast
end Transport.FlowWord

end STLC3
