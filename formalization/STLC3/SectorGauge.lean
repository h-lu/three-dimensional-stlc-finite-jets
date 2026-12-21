/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DualEuler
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

/-- R and S measure the group. U and V are the units of the new
coordinates, with the same unit for the two transverse coordinates. -/
structure Gauge (κ : Type) where
  e : κ
  R : Value tiny
  S : Value tiny
  U : Value tiny
  V : Value tiny
  d : κ → Value tiny

namespace Gauge
variable (T : Gauge κ) (G : FlowWord κ n) (i : Fin n) (u : ℝ → ℝ)

def clock (b : κ) := unitFn (T.d b)

def portion (B : Set κ) : Portion κ n :=
  ⟨G.A,G.l,T.e,B,G.Y,G.F,G.F.stretch T.U T.V,T.clock,
    fun s => (unitFn T.V s)⁻¹,fun _ => 1,unitFn (T.R/T.U),
    fun s => G.ξ s / unitFn T.V s⟩

def seg := (T.portion G ∅).slot i
def site := (T.seg G i).atArc u
def sample (b : κ) := (T.seg G i).sample (G.Y b) (T.clock b) u
def probe (b : κ) (k : ℕ) := (T.seg G i).probe (G.Y b) (T.clock b) k u
def speed (b : κ) := (T.site G i u).a (T.sample G i u b)
def slope (b : κ) := (T.site G i u).b (T.sample G i u b)
def σ := T.R/T.U

lemma weight (s : ℝ) : (T.seg G i).weight s = s := mul_one _

lemma marked_slot (B : Set κ) : (T.portion G B).slot i = T.seg G i := rfl

lemma axial : (T.seg G i).Axial :=
  Eventually.of_forall fun s => ⟨inv_ne_zero (unit_pos _ _).ne',G.F.stretch_ez _ _ s⟩

lemma time_positive (s : ℝ) (b : κ) : 0 < T.clock b s := unit_pos _ _

end Gauge

/-- Conditions shared by the two changes of units in §19. -/
structure Fits (G : FlowWord κ n) (T : Gauge κ) (o : κ → Option ℕ) : Prop
    extends G.Transverse T.e o T.R T.S where
  namedU : Named T.U
  namedV : Named T.V
  namedD : ∀ b, Named (T.d b)
  upos : 0 < T.U
  vpos : 0 < T.V
  dpos : ∀ b, 0 < T.d b
  lower : T.R ≤ T.U
  upper : T.U ≲ₐ 1
  shape : T.V = T.U ∨ (T.U = T.R ∧ T.V = T.S)
  dref : T.d T.e = T.U
  dsmall : ∀ b, T.d b ≲ₐ 1
  fast_unit : ∀ b, G.Y b 0 ≠ 0 → T.d b ≲ₐ T.U
  orders : ∀ b, T.d b * AxisChoice.size (o b) T.R ≲ₐ T.S
  payments : ∀ b, T.d b * G.charge ≲ₐ T.S
  duration : ∀ i, G.duration i ≪ₐ T.d (G.l i)

end Transport.FlowWord

end STLC3
