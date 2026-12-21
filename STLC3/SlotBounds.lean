/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OffsetCore
public import STLC3.SlotFreezing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale
variable {Ω : Type} {U : Ultrafilter Ω}

namespace Site
variable {A : Site U} {V W K : Ω → Jet} {H L : Ω → Hess} {j : Ω → State}
    {w r : Ω → ℝ} {x y z₀ M N D : Value U} {k : ℕ}

/-- The pointwise bounds in (firstscale) or (secondscale) that need
to be checked using the parameter tangent of the selection. -/
structure Rows (A : Site U) (V : Ω → Jet) : Prop where
  left : A.πK V ≲ₐ 1
  right : A.ψK V ≲ₐ 1/A.σ
  priceRow : A.ξ*A.π ≲ₐ A.a V
  firstRow : A.P*A.π ≲ₐ 1
  secondRow : A.P*A.ψ ≲ₐ 1/A.σ
  extra : A.ξ*A.ψ ≲ₐ A.a V ∨ A.Ee = 0

end Site
end Transport

namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

structure Bounds (B : Slot) (u : ℝ → ℝ) : Prop extends B.Regular u where
  core : (B.atArc u).Core
  letter : (B.atArc u).Letter (B.active u)
  cost : (B.atArc u).val (B.active u) ≲ₐ (B.atArc u).ξ
  positive : 0 < (B.atArc u).a (B.active u)
  parameter : mag tiny (fun s => ((B.atArc u).B s).dp) ≲ₐ 1
  rows : (B.atArc u).Rows (B.active u)
  selected : (B.moved u).Rows (B.active u)
  hess : mag tiny (B.curve u) ≲ₐ 1
  first : mag tiny (fun s => (B.probe B.V B.d 1 u s).D) ≲ₐ 1

namespace Bounds
variable (h : B.Bounds u)
include h

lemma active : (B.atArc u).Active (B.active u) :=
  ⟨h.letter,h.positive,h.cost,h.toRegular.price.trans h.cost⟩

lemma steady : (B.atArc u).Steady (B.active u) :=
  ⟨h.core,h.active,h.rows.left,h.rows.priceRow,h.rows.firstRow⟩

lemma offset : (B.atArc u).Offset (B.active u) (B.lag u) :=
  ⟨h.positive,h.letter.second,h.toRegular.step⟩

lemma marked : (B.moved u).Marked (B.active u) :=
  ⟨h.offset.core h.core h.cost,h.offset.active h.active,
    h.offset.parameter h.core h.letter h.parameter,h.toRegular.reference,
    h.selected.left,h.selected.right,h.selected.priceRow,
    h.selected.firstRow,h.selected.secondRow,h.selected.extra⟩

lemma variation (hw : AnalyticAt ℝ W 0)
    (g : (B.atArc u).Letter (B.sample W t u))
    (hg : (B.atArc u).πK (B.sample W t u) ≲ₐ 1)
    (hp : (B.atArc u).c (B.sample W t u)*(B.atArc u).πE ≲ₐ 1) :
    (B.atArc u).dotA (B.active u) (B.sample W t u) (B.rate u) ≲ₐ
      (B.atArc u).a (B.active u) + |(B.atArc u).a (B.sample W t u)| :=
  h.steady.variation g hg hp h.toRegular.step h.toRegular.log
    (h.toRegular.transverse t hw) (h.toRegular.transverse B.d h.vel)

lemma relative :
    (B.atArc u).dotA (B.active u) (B.active u) (B.rate u) ≲ₐ
      (B.atArc u).a (B.active u) :=
  h.steady.relative h.toRegular.log

lemma switch {Q : ℝ → Jet} (g : (B.atArc u).Active Q) :
    (B.atArc u).pair (B.active u) Q - (B.atArc u).a (B.active u)*(B.atArc u).a Q*
      ((B.atArc u).S Q - (B.atArc u).S (B.active u)) ≲ₐ (B.atArc u).ξ :=
  h.steady.switch (mag_row h.parameter h.core.vertical) g

lemma value :
    (B.atArc u).F (B.active u) - (B.moved u).a (B.active u)*(B.atArc u).S (B.active u)
      ≲ₐ |(B.atArc u).P|+(B.atArc u).ξ :=
  h.offset.value h.marked

end Bounds
end Slot
end Transport
end STLC3
