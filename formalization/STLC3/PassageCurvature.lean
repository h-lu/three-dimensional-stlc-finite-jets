/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiftVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

namespace Passage
variable (W : h.Passage P g l r x j j' z) (A : f.Scene b α μ R k)
    {J : Individual C (i x)} {L₀ : Individual C (i z)}
include W

lemma ordered : x < z := (W.complete.before.trans_le W.complete.path.order).trans W.complete.after

include A in
lemma passage_level : (f.spot C x 1).y ∼ₐ (f.spot C z 0).y :=
  (W.bridge A W.left W.right W.complete.path W.complete.before W.complete.after
    W.complete.first W.complete.last).level

variable (U : h.Reads g J) (U' : h.Reads g L₀)
include A U U'


lemma curvature (hs : J.Size (f.spot C x 1) (f.slotCharge x) (grain^L))
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ grain^L)
    (hl : f.slotCharge z*C.l₀ (i z) (f.spot C z 0) ≲ₐ grain^L)
    (hy : grain^L ≲ₐ (f.spot C x 1).y) :
    Slack (scalar tiny (L₀.key.2:ℝ)*L₀.amount (f.spot C z 0))
      (scalar tiny (J.key.2:ℝ)*J.amount (f.spot C x 1)) (grain^L) := by
  have hb := (W.initial A).toBasic
  have hc := (W.final A).toBasic
  have hq := W.passage_level A
  have hy' := hy.trans hq.upper
  have hz := (W.hold A U hs ht).level
  have hz' := (W.arrive A U hs ht).finish.level
  obtain ⟨_,hw⟩ := hb.fits
  obtain ⟨_,hw'⟩ := hc.fits
  obtain ⟨Z⟩ := hb.zoom hw hy hz
  obtain ⟨Z'⟩ := hc.zoom hw' hy' hz'
  obtain ⟨R₀⟩ := Z.extension W.neg (W.initial A) (W.large U) hs.height hz
  obtain ⟨R₁⟩ := Z'.extension W.neg (W.final A) (W.small U') (W.arrival_amount A U U' hs ht hl) hz'
  obtain ⟨D₀,⟨D₁⟩⟩ := W.reset A ht hy (Φ := R₀.up) U hs
    analyticAt_const rfl (analytic_snd _) rfl R₀.opening
  obtain ⟨T₀⟩ := target hc hy'
  obtain ⟨E⟩ := matched R₀ R₁ D₀ T₀ (R₀.match_level R₁ hb hq)
  have hn := E.inequality D₁ A W.ordered W.left.cell.2 W.right.cell.2 hs.fee hl
  exact (R₁.amount.scale _).slack (R₀.amount.scale _) (pow_nonneg grain_pos.le _)
    (by rwa [mul_comm,mul_comm (J.key.2:ℝ)])

end Passage
end Node
end Hierarchy.Family

end STLC3
