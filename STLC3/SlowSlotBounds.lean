/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowUnits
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

variable {o : State}

namespace Reference
variable (H : G.Reference a o M e)
include H

lemma parameters (i : Fin n) : ((G.plain e).slot i).Parameters :=
  ⟨one.tuple_const identityMap.toContinuousLinearMap,one.tuple_const identityMap.symm.toContinuousLinearMap,
    one.const 1,one.const 1,one.const 1,one.const 1,one.const 1,H.slow.known⟩

lemma regular_at (i : Fin n) (hk : one.known u)
    (hu : ∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) :
    ((G.plain e).slot i).Regular u := by
  have hv := hu.filter_mono tiny_le
  refine ⟨hk,hu,H.slow.state i,H.slow.dual i,H.slow.zero i,H.slow.field e,
    H.slow.field (G.l i),regular.point.call (tendsto_id.mono_left nhdsWithin_le_nhds)
      (H.slow.time i),?_,same 1,?_,H.slow.moving i hv,?_⟩
  · filter_upwards [tiny_pos] with s hs
    rw [G.weight]
    exact ⟨one_ne_zero,hs.ne',1,one_ne_zero,fun x y => (one_mul _).symm⟩
  · rw [G.span]
    exact (H.slow.length i).weak
  filter_upwards [H.basis i hv] with s hs
  rw [G.body,G.weight,Slot.ref]
  change (G.A i).Independent G.F (units identityMap 1 (G.Y e)) s _
  rw [unscaled_field]
  exact hs

lemma shift (i : Fin n) (h : ((G.plain e).slot i).Regular u) :
    (G.site e i u).Offset (G.sample i u (G.Y (G.l i))) (((G.plain e).slot i).lag u) :=
  ⟨H.moving i (h.range.filter_mono tiny_le),(H.letter i (h.range.filter_mono tiny_le) _).second,
    h.step⟩

lemma probe_derivative (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    mag tiny (fun s => (((G.plain e).slot i).probe (G.Y b) 1 k u s).D) ≲ₐ 1 := by
  rw [G.probe]
  exact mag_limit ((ad_analytic (H.slow.field e) (H.slow.field b) k).fderiv.continuousAt.tendsto.comp
    (H.slow.limit i hu))

lemma bounds (i : Fin n) (h : ((G.plain e).slot i).Regular u) :
    ((G.plain e).slot i).Bounds u := by
  have hu := h.range.filter_mono tiny_le
  refine ⟨h,?_,?_,?_,?_,?_,?_,?_,?_,H.probe_derivative i hu (G.l i) 1⟩
  · rw [G.atArc]; exact H.core i hu
  · rw [G.atArc,G.live]; exact H.letter i hu _
  · rw [G.atArc,G.live]; exact (H.slow.charge_bound _ hu).1
  · rw [G.atArc,G.live]; exact H.moving i hu
  · rw [G.atArc]; exact H.slow.dual_d _ hu
  · rw [G.atArc,G.live]; exact (H.first i hu).rows
  · rw [Slot.moved,G.atArc,G.live]
    exact (H.first i hu).selected (H.shift i h) (H.letter _ hu _).first
  rw [G.curve]
  exact mag_limit ((H.slow.field (G.l i)).fderiv.fderiv.continuousAt.tendsto.comp (H.slow.limit i hu))

end Reference
end FlowWord
end Transport
end STLC3
