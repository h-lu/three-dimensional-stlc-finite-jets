/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorGauge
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

namespace Fits
variable (h : G.Fits T o)
include h

lemma up : along tiny (unitFn T.U) = T.U := h.namedU.realize h.upos
lemma vp : along tiny (unitFn T.V) = T.V := h.namedV.realize h.vpos
lemma clock (b : κ) : along tiny (T.clock b) = T.d b := (h.namedD b).realize (h.dpos b)

lemma width : T.V ≲ₐ T.U := by
  rcases h.shape with he|he
  · rw [he]
  rw [he.1,he.2]
  exact h.toFast.aspect h.toSizes

lemma r_bound : T.R ≲ₐ T.U := below h.horizontal.pos.le h.lower

lemma σpos : 0 < T.σ := div_pos h.horizontal.pos h.upos

lemma σle : T.σ ≤ 1 := (div_le_iff₀ h.upos).mpr (by rw [one_mul]; exact h.lower)

lemma σactual : along tiny (unitFn (T.R/T.U)) = T.σ :=
  (h.horizontal.named.div h.namedU).realize h.σpos

lemma scale (i : Fin n) (u : ℝ → ℝ) : (T.site G i u).σ = T.σ := h.σactual

lemma price_eq (i : Fin n) (u : ℝ → ℝ) : (T.site G i u).ξ = G.charge/T.V := by
  change G.charge / along tiny (unitFn T.V) = _
  rw [h.vp]

lemma span (i : Fin n) : along tiny (T.seg G i).span = G.duration i / T.d (G.l i) := by
  change G.duration i / along tiny (T.clock (G.l i)) = _
  rw [h.clock]

lemma short_span (i : Fin n) : along tiny (T.seg G i).span ≪ₐ 1 := by
  rw [h.span]
  exact (h.duration i).ratio_small (h.dpos _).ne'

lemma span_pos (i : Fin n) : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (T.seg G i).span s :=
  (h.positive i).mono fun _ hs => div_pos hs (unit_pos _ _)

lemma early : T.R * G.charge ≲ₐ T.S := by
  have he := h.payments T.e
  rw [h.dref] at he
  exact (h.r_bound.mul_right _).trans he

lemma cost_small (i : Fin n) : G.duration i * G.charge ≪ₐ T.S :=
  ((h.duration i).mul_right _).trans (h.payments _)

lemma px (i : Fin n) (hu : Inside u) : G.px i u ≲ₐ T.S/T.R :=
  h.toFast.axial_control h.toSizes h.early h.cost_small i hu

lemma dpx (i : Fin n) (hu : Inside u) : G.dpAt i u G.F.ex ≲ₐ T.S/T.R :=
  h.toFast.dp_control h.toSizes h.early h.cost_small i hu

lemma jx (i : Fin n) (hu : Inside u) : G.jx i u ≲ₐ T.R :=
  h.column_bound i hu _ h.horizontal.solid (fun _ hw => h.horizontal.upper _ _ (fixed_inside hw))

lemma jy (i : Fin n) (hu : Inside u) : G.jy i u ≲ₐ T.S :=
  h.column_bound i hu _ h.lateral.solid (fun _ hw => h.lateral.upper _ _ (fixed_inside hw))

lemma jy_unit (i : Fin n) (hu : Inside u) : T.S ≲ₐ G.jy i u :=
  h.column_unit h.lateral h.fixed i hu

lemma jy_ne (i : Fin n) (hu : Inside u) : G.jy i u ≠ 0 := fun he =>
  h.lateral.pos.ne' ((he ▸ h.jy_unit i hu : T.S ≲ₐ 0).zero)

lemma speed_x (i : Fin n) (hu : Inside u) (b : κ) : T.d b * G.vx i u b ≲ₐ T.U := by
  by_cases he : G.Y b 0 = 0
  · exact (h.dsmall b).unit_mul ((h.slow_velocity i hu he _).trans
      ((h.horizontal.upper i _ hu).trans h.r_bound))
  exact (h.fast_unit b he).mul_bound (h.velocity _ hu _ _)

lemma jets (i : Fin n) (hu : Inside u) (hb : Vanishes G.F (G.Y b) L (o b)) (k : ℕ) :
    T.d b * (T.R^k * G.fieldAt i u L (ad (G.Y T.e) (G.Y b) k)) ≲ₐ T.S :=
  h.toFast.transverse_paid h.toSizes (h.dsmall b) (h.payments b) (h.orders b) i hu hb k

end Fits
end Transport.FlowWord

end STLC3
