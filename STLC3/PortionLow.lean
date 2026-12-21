/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionRibbon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {f : Fin n → Domain → ℝ}

namespace Profile
variable (H : B.Profile m)

lemma moving (x : Place n (Value tiny)) : 0 < H.tape.speed x :=
  (H.geometry.checked x.slot).moving x.inside

lemma bounded (r : κ) (x : Place n (Value tiny)) : H.tape.a r x ≲ₐ 1 :=
  (H.geometry.checked x.slot).bounded r x.inside

lemma peaks : Peaks univ H.tape.size :=
  max_get (f := fun i => (B.slot i).S) fun i => (H.geometry.checked i).smooth_S
lemma pmax : Peaks univ (fun x => |H.tape.P x|) :=
  max_get (f := B.price) fun i => (H.geometry.checked i).smooth_P

include H in
lemma validPoint (x : Place n (Value tiny)) :
    ∀ᶠ s in tiny, ((B.slot x.slot).point (s,x.frac s)).Valid := by
  filter_upwards [H.valid,x.inside] with s hs hx
  exact ((hs x.slot).all _ hx).basis.valid

lemma ref (x : Place n (Value tiny)) : H.tape.a B.E x = 1 :=
  along_eq.mpr ((H.validPoint x).mono fun _ hv => hv.left)

lemma zero (x : Place n (Value tiny)) : H.tape.Z B.E x = 0 := by
  change OnStrip.observe x.frac ((B.slot x.slot).Z (B.Y B.E) (B.d B.E) 0) = 0
  unfold OnStrip.observe
  have he := (B.slot x.slot).Z_zero x.frac (B.Y B.E) (B.d B.E)
  unfold Sheet.path at he
  rw [he]
  exact along_eq.mpr (Eventually.of_forall fun _ => Point.ref_zero _)

lemma played (hx : B.label x = B.E) (s : ℝ) :
    (B.slot x.slot).played (s,x.frac s) = ((B.slot x.slot).point (s,x.frac s)).E := by
  change B.l x.slot = B.E at hx
  change jet (units (B.L s) (B.d (B.l x.slot) s) (B.Y (B.l x.slot)))
    (B.state x.slot (s,x.frac s)) =
    jet (units (B.L s) (B.d B.E s) (B.Y B.E)) (B.state x.slot (s,x.frac s))
  rw [hx]

lemma quiet (hx : B.label x = B.E) : H.tape.S x = 0 := by
  apply along_eq.mpr
  filter_upwards [H.validPoint x] with s hv
  change ((B.slot x.slot).point (s,x.frac s)).S ((B.slot x.slot).played (s,x.frac s)) = 0
  rw [played hx,Point.S,Point.G,Point.ell_ref _ hv]
  simp

lemma pivot (hx : B.label x = B.E) : H.tape.P x ≲ₐ H.tape.ξ := by
  have g := H.geometry.checked x.slot
  apply g.data.P.transfer (OnStrip.parameter g.data.ξ) _ x.inside
  intro u hu hv
  have hh := (g.bounds u hu hv).cost
  change B.l x.slot = B.E at hx
  change ((B.slot x.slot).atArc u).val ((B.slot x.slot).sample
    (B.Y (B.l x.slot)) (B.d (B.l x.slot)) u) ≲ₐ _ at hh
  rw [hx] at hh
  exact hh

lemma adjusted (x : Place n (Value tiny)) :
    ∃ v, 0 < v ∧ v - H.tape.speed x ≲ₐ B.T * H.tape.speed x ∧
      (B.label x = B.E → v = 1) ∧
      H.tape.Z (B.label x) x - v * H.tape.S x ≲ₐ |H.tape.P x| + H.tape.ξ := by
  obtain ⟨w,hw⟩ := (H.geometry.checked x.slot).value x.inside
  refine ⟨w,hw.pos,hw.close.trans ((H.geometry.positive.term x.slot).mul_right _),?_,hw.value⟩
  intro he
  have hh : w = H.tape.speed x := hw.fix (H.quiet he)
  rw [hh,Tape.speed,show H.tape.l x = B.E from he,H.ref]

end Profile
end Portion
end Transport
end STLC3
