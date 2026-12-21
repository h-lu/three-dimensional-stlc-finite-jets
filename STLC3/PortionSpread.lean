/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpreadJoin
public import STLC3.PortionMass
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
variable (H : B.Profile m) {a b u₀ v₀ : Place n (Value tiny)}
    {K M J : Value tiny}

lemma same_spread (r : κ) (hxy : x ≤ y) (he : x.slot = y.slot) :
    Spread B.T (H.mass x y) (H.tape.a r x) (H.tape.a r y) := by
  have p := Place.range hxy he
  have hh := (H.geometry.checked x.slot).spread (H.geometry.length _) p r p.start p.stop
  have hn := mul_nonneg H.geometry.positive.total_nn (abs_nonneg (H.tape.a r x))
  have hm := H.nonnegative hxy
  have ht := H.geometry.positive.span hxy
  have hf := (H.mass_bounds hxy he).1
  rw [B.time_diff he] at ht hf
  rw [mul_add] at hh
  have hy : H.tape.a r y = OnStrip.observe y.frac (B.coeff r x.slot) :=
    Place.read _ he.symm y.along_frac.symm
  rw [hy]
  exact hh.take (hf.trans (Scale.last hn hm)) ((ht.mul_right _).trans (Scale.first hn hm))

lemma ordered_spread (r : κ) (hxy : x ≤ y) :
    Spread B.T (H.mass x y) (H.tape.a r x) (H.tape.a r y) := by
  have ht := H.geometry.positive.total_nn
  have hm := H.nonnegative hxy
  refine Place.pieces hxy (fun a b => Spread B.T (H.mass x y) (H.tape.a r a) (H.tape.a r b))
    ?_ ?_ (fun _ _ _ _ _ h₁ h₂ => Spread.join H.geometry.short ht hm h₁ h₂)
  · intro a ha b hb hab he
    exact Spread.enlarge ht hm (below (H.nonnegative hab) (H.mono ha.1 hab hb.2))
      (H.same_spread r hab he)
  intro a _ b _ he
  have hj : H.tape.a r a = H.tape.a r b :=
    H.geometry.positive.same_switch (f := B.coeff r)
      (H.geometry.connected.mono fun _ hg => hg.coeff r) he
  rw [Spread,hj,sub_self]
  exact no_size _

lemma spread (r : κ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    H.tape.a r y-H.tape.a r x ≲ₐ B.T * |H.tape.a r x| + H.mass a b := by
  have ht := H.geometry.positive.total_nn
  have hm := H.nonnegative (hx.1.trans hx.2)
  rcases le_total x y with h|h
  · exact Spread.enlarge ht hm (below (H.nonnegative h) (H.mono hx.1 h hy.2))
      (H.ordered_spread r h)
  exact Spread.symm H.geometry.short ht hm
    (Spread.enlarge ht hm (below (H.nonnegative h) (H.mono hy.1 h hx.2))
      (H.ordered_spread r h))

end Profile
end Portion
end Transport
end STLC3
