/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxJacobian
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

namespace LocalBox
variable (h : G.LocalBox T o)
include h

lemma velocity_change (L : Axis) (M : Value tiny) (hm : Solid M)
    (he : ∀ s v, L (G.F.stretch T.U T.V s v) = L v / unitFn M s)
    (ha : along tiny (unitFn M) = M)
    (i j : Fin n) (hu : Inside u) (hv : Inside v) (b : κ) :
    T.d b * (G.fieldAt i u L (G.Y b) - G.fieldAt j v L (G.Y b)) ≪ₐ M := by
  have ht := h.dsmall b
  have hs : Solid (M/T.d b) := hm.trans (Dominated.into_ratio
    (by rw [mul_comm]; exact ht.bounded _) (h.dpos _).ne')
  have hd (l : Fin n) (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
      along tiny (fun s => fractionDr (L ∘ G.Y b ∘ (G.A l).q) (s,w)) ≪ₐ M/T.d b := by
    let r := fun s => fderiv ℝ (G.Y b) (G.q l (fun _ => w) s)
      (G.value l (fun _ => w) (G.Y (G.l l)) s)
    have hc : T.d b * T.d (G.l l) * along tiny (L ∘ r) ≲ₐ M := by
      have hx := fixed_row L (h.acceleration l (fixed_inside hw) b)
      simp only [map_smul,smul_eq_mul,he,along_mul,along_div,h.clock,ha,← mul_div_assoc] at hx
      simpa only [one_mul] using! hx.from_ratio hm.ne
    have hh := (h.duration l).ratio_small (h.dpos _).ne'
    have hg := ((hh.bounded _).trans hc)
    rw [← mul_assoc,← mul_assoc,mul_right_comm _ (T.d b),div_mul_cancel₀ _ (h.dpos _).ne',
      mul_right_comm _ (T.d b)] at hg
    have he' : along tiny (fun s => fractionDr (L ∘ G.Y b ∘ (G.A l).q) (s,w)) =
        G.duration l * along tiny (L ∘ r) :=
      along_eq.mpr ((h.field_rate l (fixed_inside hw) b).mono fun _ hx => hx L)
    rw [he']
    exact hg.into_ratio (h.dpos _).ne'
  have hg := real_travel (h.field_trace b L) hs hd i j hu hv
  have hh := hg.mul_right (T.d b)
  rw [div_mul_cancel₀ _ (h.dpos _).ne',mul_comm] at hh
  exact hh

lemma vx_change (i j : Fin n) (hu : Inside u) (hv : Inside v) (b : κ) :
    T.d b * (G.vx i u b - G.vx j v b) ≪ₐ T.R := by
  have hm : Solid T.U := h.uscale.symm ▸ h.horizontal.solid
  exact h.uscale ▸ h.velocity_change G.F.X₁ T.U hm (G.F.stretch_x T.U T.V) h.up i j hu hv b

lemma vy_change (i j : Fin n) (hu : Inside u) (hv : Inside v) (b : κ) :
    T.d b * (G.vy i u b - G.vy j v b) ≪ₐ T.S := by
  have hm : Solid T.V := h.vscale.symm ▸ h.lateral.solid
  exact h.vscale ▸ h.velocity_change G.F.Y₁ T.V hm (G.F.stretch_y T.U T.V) h.vp i j hu hv b

end LocalBox
end Transport.FlowWord

end STLC3
