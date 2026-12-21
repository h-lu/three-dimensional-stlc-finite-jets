/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeReadings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open SecondOrder

lemma tangent_linear {A : Sheet} {z : Domain} (hq : AnalyticAt ℝ A.q z)
    (L : BasisMap) (d c w : ℝ) :
    delta (A.linear L d c).q w z = L (delta A.q w z) := by
  rw [linear_tangent hq,← map_smul,delta,← map_smul]
  simp [delta]

end Transport.Sheet

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

namespace Fits
variable (h : G.Fits T o)
include h

lemma parameters (i : Fin n) : (T.seg G i).Parameters :=
  ⟨G.F.stretch_known _ _,G.F.symm_known _ _,unit_known _,unit_known _,
    one.inv (unit_known _),one.const 1,unit_known _,one.div h.known (unit_known _)⟩

lemma ref_clock : T.clock T.e = unitFn T.U := by rw [Gauge.clock,h.dref]

lemma axes (i : Fin n) (hu : Inside u) :
    ∀ᶠ s in tiny, ((T.site G i u).B s).E = ⟨G.F.ex,0⟩ ∧
      ((T.site G i u).B s).J = G.F.stretch T.U T.V s (G.J i u s) := by
  filter_upwards [h.moving i hu,(h.limit i hu).eventually h.axis.eventuallyEq_nhds,
    (h.limit i hu).eventually (h.field T.e).eventually_analyticAt] with s hs he ha
  constructor
  · change jet (units (G.F.stretch T.U T.V s) (T.clock T.e s) (G.Y T.e))
      (G.F.stretch T.U T.V s (G.q i u s)) = _
    rw [h.ref_clock,jet,G.F.stretch_ref _ _ _ he.eq_of_nhds,units_D ha,he.fderiv_eq]
    simp
    apply ContinuousLinearMap.ext
    intro z
    change unitFn T.U s • (0:State) = 0
    rw [smul_zero]
  change delta ((G.A i).linear _ _ _).q ((T.seg G i).weight s) (s,u s) = _
  rw [T.weight,Sheet.tangent_linear hs.state]
  rfl

omit h in
lemma vertical_eq (i : Fin n) (u : ℝ → ℝ) : (T.site G i u).z = G.pz i u :=
  along_eq.mpr (Eventually.of_forall fun s =>
    Sheet.linear_vertical (G.A i) G.F (s,u s) (T.clock (G.l i) s) (G.F.stretch_ez T.U T.V s))

lemma det (i : Fin n) (hu : Inside u) :
    along tiny (fun s => area G.F ((T.site G i u).B s).J ((T.site G i u).B s).E.v) =
      -(G.jy i u / T.V) := by
  rw [← h.vp]
  apply along_eq.mpr
  filter_upwards [h.axes i hu] with s hs
  rw [hs.1,hs.2,G.F.det_eq]
  simp only [G.F.yx,G.F.xx,mul_zero,mul_one,zero_sub,G.F.stretch_y]
  rfl

lemma regular_at (i : Fin n) (hk : one.known u)
    (hu : ∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) : (T.seg G i).Regular u := by
  have hv := hu.filter_mono tiny_le
  refine ⟨hk,hu,h.state i,h.dual i,h.zero i,h.field T.e,h.field (G.l i),
    regular.point.call (tendsto_id.mono_left nhdsWithin_le_nhds) (h.time i),?_,
    same 1,(h.short_span i).weak,h.moving i hv,?_⟩
  · filter_upwards [tiny_pos] with s hs
    rw [T.weight]
    exact ⟨(unit_pos _ _).ne',hs.ne',G.F.stretch_plane ..⟩
  have hp : ∀ᶠ s in tiny, ((T.site G i u).B s).z ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro he
    have hz : (T.site G i u).z = 0 := along_eq.mpr he
    rw [vertical_eq] at hz
    exact one_ne_zero ((hz ▸ h.vertical_unit i hv : (1:Value tiny) ≲ₐ 0).zero)
  have hd : ∀ᶠ s in tiny, area G.F ((T.site G i u).B s).J ((T.site G i u).B s).E.v ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro he
    exact neg_ne_zero.mpr (div_ne_zero (h.jy_ne i hv) h.vpos.ne')
      ((h.det i hv).symm.trans (along_eq.mpr he))
  filter_upwards [h.moving i hv,hp,hd,
    (h.limit i hv).eventually (h.field T.e).eventually_analyticAt] with s hs hp' hd' ha
  have hl := hs.linear (G.F.stretch T.U T.V s) (T.time_positive s (G.l i)).ne' (unitFn T.V s)⁻¹
  exact ⟨hl.state,hl.dual,units_analytic _ _ ha,hp',hd'⟩

end Fits
end Transport.FlowWord

end STLC3
