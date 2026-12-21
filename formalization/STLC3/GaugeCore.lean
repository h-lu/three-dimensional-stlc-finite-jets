/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeDual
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

lemma core (i : Fin n) (g : (T.seg G i).Regular u) : (T.site G i u).Core := by
  have hu := g.range.filter_mono tiny_le
  refine ⟨g.well,?_,?_,?_,?_,h.dual_norm i hu,mag_const G.F.ez,?_,?_,?_⟩
  · rw [vertical_eq]
    exact h.vertical_unit i hu
  · rw [h.price_eq]
    exact div_pos h.price h.vpos
  · rw [h.scale]
    exact h.σpos
  · rw [h.scale]
    exact h.σle
  · exact (mag_eq (f := fun s => ((T.site G i u).B s).E.v)
      (g := fun _ => G.F.ex) ((h.axes i hu).mono fun _ he => congrArg Jet.v he.1)).symm ▸
      mag_const G.F.ex
  · have he : (fun s => ((T.site G i u).B s).E.D) =ᶠ[tiny] (fun _ => 0) :=
      (h.axes i hu).mono fun _ hs => congrArg Jet.D hs.1
    rw [mag_eq he]
    exact mag_const _
  rw [h.tangent_pair _ hu,h.price_eq]
  exact (h.tangent i u hu).divisor h.vpos.ne'

lemma no_vertical (i : Fin n) (hu : Inside u) :
    (T.site G i u).Ee = 0 ∧ (T.site G i u).πE = 0 := by
  constructor <;> apply along_eq.mpr <;> filter_upwards [h.axes i hu] with s hs <;>
    rw [hs.1] <;> simp

lemma paid (i : Fin n) (u : ℝ → ℝ) (b : κ) :
    (T.site G i u).val (T.sample G i u b) =
      (G.pay i u (G.Y b) / T.V) * T.d b := by
  rw [← h.vp,← h.clock b]
  apply along_eq.mpr
  filter_upwards with s
  change ((G.A i).linear (G.F.stretch T.U T.V s) (T.clock (G.l i) s)
    (unitFn T.V s)⁻¹).payment (units (G.F.stretch T.U T.V s) (T.clock b s) (G.Y b)) (s,u s) =
      (G.A i).payment (G.Y b) (s,u s) / unitFn T.V s * T.clock b s
  rw [Sheet.linear_payment,div_eq_inv_mul]
  ring

lemma letter_cost (i : Fin n) (hu : Inside u) {D : Value tiny} (hd : T.d (G.l i) ≲ₐ D) :
    (T.site G i u).val (T.sample G i u (G.l i)) ≲ₐ (T.site G i u).charge D := by
  rw [h.paid,Site.charge,h.price_eq]
  exact ((h.cost i _ hu).divisor h.vpos.ne').mul hd

lemma cost_bound (i : Fin n) (hu : Inside u) :
    (T.site G i u).val (T.sample G i u (G.l i)) ≲ₐ (T.site G i u).ξ := by
  simpa only [Site.charge,mul_one] using h.letter_cost i hu (h.dsmall _)

end Fits
end Transport.FlowWord

end STLC3
