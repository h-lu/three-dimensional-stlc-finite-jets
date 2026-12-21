/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnitJets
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

lemma field_jet (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    ∀ᶠ s in tiny, T.probe G i u b k s =
      jet (units (G.F.stretch T.U T.V s) (unitFn T.U s ^ k * T.clock b s)
        (ad (G.Y T.e) (G.Y b) k)) (G.F.stretch T.U T.V s (G.q i u s)) := by
  filter_upwards [(h.limit i hu).eventually (h.field T.e).eventually_analyticAt,
    (h.limit i hu).eventually (h.field b).eventually_analyticAt] with s he hb
  change jet (ad (units (G.F.stretch T.U T.V s) (T.clock T.e s) (G.Y T.e))
    (units _ (T.clock b s) (G.Y b)) k) _ = _
  rw [h.ref_clock]
  exact jet_units _ _ _ he hb _

lemma field_value (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    ∀ᶠ s in tiny, (T.probe G i u b k s).v =
      (unitFn T.U s ^ k * T.clock b s) • G.F.stretch T.U T.V s
        (G.value i u (ad (G.Y T.e) (G.Y b) k) s) := by
  filter_upwards [h.field_jet i hu b k] with s hs
  rw [hs,jet,units_at]
  rfl

lemma field_slope (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    ∀ᶠ s in tiny, ∀ v, (T.probe G i u b k s).D v =
      (unitFn T.U s ^ k * T.clock b s) • G.F.stretch T.U T.V s
        (fderiv ℝ (ad (G.Y T.e) (G.Y b) k) (G.q i u s) ((G.F.stretch T.U T.V s).symm v)) := by
  filter_upwards [h.field_jet i hu b k,
    (h.limit i hu).eventually (ad_analytic (h.field T.e) (h.field b) k).eventually_analyticAt]
      with s hs ha v
  rw [hs,jet,units_D ha]
  rfl

lemma field_next (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    ∀ᶠ s in tiny, (T.probe G i u b k s).D G.F.ex = (T.probe G i u b (k+1) s).v := by
  filter_upwards [h.axes i hu] with s hs
  change fderiv ℝ (ad ((T.seg G i).ref s) ((T.seg G i).field _ _ s) k)
      (((T.seg G i).body s).q (s,u s)) G.F.ex =
    ad ((T.seg G i).ref s) ((T.seg G i).field _ _ s) (k+1) (((T.seg G i).body s).q (s,u s))
  have he : (T.seg G i).ref s (((T.seg G i).body s).q (s,u s)) = G.F.ex :=
    congrArg Jet.v hs.1
  have hd : fderiv ℝ ((T.seg G i).ref s) (((T.seg G i).body s).q (s,u s)) = 0 :=
    congrArg Jet.D hs.1
  rw [ad_apply,he,hd,_root_.zero_apply,sub_zero]

lemma derivative_size (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    mag tiny (fun s => fderiv ℝ (ad (G.Y T.e) (G.Y b) k) (G.q i u s)) ≲ₐ 1 :=
  mag_limit ((ad_analytic (h.field T.e) (h.field b) k).fderiv.continuousAt.tendsto.comp (h.limit i hu))

end Fits
end Transport.FlowWord

end STLC3
