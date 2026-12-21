/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastStrips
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

lemma elapsed (i : Fin n) (L : Axis) :
    ∃ u, Inside u ∧ G.coordAt i 1 L - G.coordAt i 0 L =
      G.duration i * G.fieldAt i u L (G.Y (G.l i)) := by
  let f := L ∘ (G.A i).q
  have ha : ∀ᶠ s in tiny, ∃ w ∈ Icc (0:ℝ) 1,
      f (s,1) - f (s,0) = (G.A i).τ s * L (G.Y (G.l i) ((G.A i).q (s,w))) := by
    filter_upwards [(h.solves i).filter_mono tiny_le] with s hs
    have hd (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) : HasDerivAt (fun v => f (s,v))
        ((G.A i).τ s * L (G.Y (G.l i) ((G.A i).q (s,w)))) w := by
      have hh := hs w hw
      have he := L.hasFDerivAt.comp_hasDerivAt w (fraction_deriv hh.state)
      rw [fractionDr,hh.ode.self_of_nhds,map_smul,smul_eq_mul] at he
      exact he
    obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun v => f (s,v)) _ zero_lt_one
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => hd v (Ioo_subset_Icc_self hv))
    exact ⟨v,Ioo_subset_Icc_self hv,by simpa using he.symm⟩
  obtain ⟨u,hu⟩ := select_eventually ha
  exact ⟨u,hu.mono fun _ he => he.1,along_eq.mpr (hu.mono fun _ he => he.2)⟩

lemma fast_duration (i : Fin n) (hf : G.Y (G.l i) 0 ≠ 0)
    (hi : G.x i 0 ≲ₐ R) (he : G.x i 1 ≲ₐ R) : G.duration i ≲ₐ R := by
  obtain ⟨u,hu,hu'⟩ := h.elapsed i G.F.X₁
  have hh := (h.fast_velocity i hu hf).mul_left (G.duration i)
  rw [mul_one,vx,← hu'] at hh
  exact hh.trans (he.sub hi)

lemma coord_diff (i : Fin n) (hu : Inside u) (L : Axis) (hm : Solid M)
    (hd : ∀ w ∈ Icc (0:ℝ) 1,
      G.duration i * G.fieldAt i (fun _ => w) L (G.Y (G.l i)) ≪ₐ M) :
    G.coordAt i u L - G.coordAt i 0 L ≪ₐ M := by
  rw [coordAt,coordAt,← along_sub,← Faint.abs_left,← mag_real]
  refine strip_travel ((h.trace L).analytic i) hm ?_ hu
  intro w hw
  rw [mag_real,Faint.abs_left,h.coord_rate i hw]
  exact hd w hw

lemma slow_x (i : Fin n) (hs : G.Y (G.l i) 0 = 0) (hu : Inside u) (hv : Inside v) :
    G.x i u ≲ₐ G.x i v := by
  let Y := fun z => G.F.X₁ ((G.A i).q z)
  obtain ⟨w,hw,hmax⟩ := Scale.strip_ceiling ((h.trace G.F.X₁).analytic i)
  have he : along tiny (fun s => fractionDr Y (s,w s)) ≪ₐ G.x i w := by
    have eq : along tiny (fun s => fractionDr Y (s,w s)) =
        G.duration i * G.vx i w (G.l i) := by
      apply along_eq.mpr
      filter_upwards [h.moving i hw] with s hs
      change fractionDr (G.F.X₁ ∘ (G.A i).q) (s,w s) = _
      rw [fractionDr,fderiv_comp _ G.F.X₁.differentiableAt hs.state.differentiableAt,
        G.F.X₁.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,hs.ode.self_of_nhds,map_smul]
      rfl
    rw [eq]
    exact ((h.length i).bounded _).trans (h.slow_velocity _ hw hs _)
  have bound {z} (hz : Inside z) : G.x i z - G.x i 0 ≪ₐ G.x i w := by
    apply Dominated.faint _ he
    apply weak
    rw [x,x,coordAt,coordAt,← along_sub,← along_abs,← along_abs,along_le]
    filter_upwards [hmax,hz] with s hm hs
    simpa only [Real.norm_eq_abs] using! hm _ hs
  have hb := (bound hw).reverse.close.2
  exact ((bound hu).trans hb).close.1.trans ((bound hv).trans hb).close.2

end Fast
end Transport.FlowWord

end STLC3
