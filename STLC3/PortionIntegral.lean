/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionSpread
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

lemma restrict_get {P : Value tiny → Prop} (hxy : x ≤ y) (he : x.slot = y.slot)
    (h : ∀ z ∈ Icc x y, P (Place.get f z)) (u : ℝ → ℝ)
    (hu : Between x.frac y.frac u) : P (OnStrip.observe u (f x.slot)) := by
  have hx := (Place.range hxy he).inside hu
  have hh := h _ (Place.contains he hu hx)
  rwa [Place.read f (ofArc_slot ..) (ofArc_pos ..)] at hh

lemma single_integral (hxy : x ≤ y) (he : x.slot = y.slot)
    (hm : 0 ≤ M) (hj : 0 ≤ J)
    (hs : ∀ z ∈ Icc x y, H.tape.size z ≤ M) (hp : ∀ z ∈ Icc x y, |H.tape.P z| ≤ J) :
    H.tape.P y - H.tape.P x ≲ₐ H.mass x y * M + B.T*(J+H.tape.ξ) := by
  have p := Place.range hxy he
  have hh := (H.geometry.checked x.slot).integral (H.geometry.length _) p hm hj
    (restrict_get (P := fun v => v ≲ₐ M) (f := fun i => (B.slot i).S) hxy he
      fun z hz => via (hs z hz))
    (restrict_get (P := fun v => v ≲ₐ J) (f := B.price) hxy he
      fun z hz => via (hp z hz))
  have hn := mul_nonneg (H.nonnegative hxy) hm
  have ht := mul_nonneg H.geometry.positive.total_nn (add_nonneg hj (H.fee x.slot).le)
  have hd := H.geometry.positive.span hxy
  have ha := (H.mass_bounds hxy he).1
  rw [B.time_diff he] at hd ha
  rw [mul_add,← mul_assoc] at hh
  have hy : H.tape.P y = OnStrip.observe y.frac (B.price x.slot) :=
    Place.read _ he.symm y.along_frac.symm
  rw [hy]
  exact hh.take ((ha.mul_right M).trans (Scale.first hn ht))
    ((hd.mul_right _).trans (Scale.last hn ht))

lemma integral (hxy : x ≤ y) (hm : 0 ≤ M) (hj : 0 ≤ J)
    (hs : ∀ z ∈ Icc x y, H.tape.size z ≤ M) (hp : ∀ z ∈ Icc x y, |H.tape.P z| ≤ J) :
    H.tape.P y - H.tape.P x ≲ₐ H.mass x y * M + B.T*(J+H.tape.ξ) := by
  refine Place.pieces hxy (fun a b => H.tape.P b - H.tape.P a ≲ₐ
    H.mass x y * M + B.T*(J+H.tape.ξ)) ?_ ?_ ?_
  · intro a ha b hb hab he
    have hi := Icc_subset_Icc ha.1 hb.2
    have hh := H.single_integral hab he hm hj (fun z hz => hs z (hi hz))
      (fun z hz => hp z (hi hz))
    exact hh.trans (below (add_nonneg (mul_nonneg (H.nonnegative hab) hm)
      (mul_nonneg H.geometry.positive.total_nn (add_nonneg hj (H.fee x.slot).le)))
      (add_le_add_left (mul_le_mul_of_nonneg_right (H.mono ha.1 hab hb.2) hm) _))
  · intro a _ b _ he
    have hj : H.tape.P a = H.tape.P b :=
      H.geometry.positive.same_switch (f := B.price)
        (H.geometry.connected.mono fun _ hg => hg.price) he
    rw [hj,sub_self]
    exact no_size _
  intro a b c _ _ ha hb
  simpa only [sub_add_sub_cancel] using hb.add ha

lemma shift (hxy : x ≤ y) (hc : Single H.tape.l x y)
    (hm : 0 ≤ M) (hj : 0 ≤ J) (hk : 0 ≤ K)
    (hs : ∀ z ∈ Icc x y, H.tape.size z ≲ₐ M) (hp : ∀ z ∈ Icc x y, H.tape.P z ≲ₐ J)
    (hy : ∀ z ∈ Icc x y, H.tape.Y (H.tape.l z) z ≲ₐ K) :
    H.tape.S y - H.tape.S x ≲ₐ
      B.T * (M + (K + H.tape.ξ/H.tape.speed x + J)/H.tape.σ) := by
  have he := (Place.single H.geometry.reduced hxy).mp hc
  have p := Place.range hxy he
  have hh := (H.geometry.checked x.slot).shift (H.geometry.length _) p hm hj hk
    (restrict_get (P := fun v => v ≲ₐ M) (f := fun i => (B.slot i).S) hxy he
      fun z hz => Dominated.abs_left.mp (hs z hz))
    (restrict_get (P := fun v => v ≲ₐ J) (f := B.price) hxy he hp)
    (restrict_get (P := fun v => v ≲ₐ K) (f := B.signal (B.label x) 1) hxy he
      fun z hz => by have hn := hy z hz; rw [hc z hz] at hn; exact hn)
  have hd := H.geometry.positive.span hxy
  rw [B.time_diff he] at hd
  have hz : H.tape.S y = OnStrip.observe y.frac (B.slot x.slot).S :=
    Place.read (fun i => (B.slot i).S) he.symm y.along_frac.symm
  rw [hz]
  exact hh.trans (hd.mul_right _)

end Profile
end Portion
end Transport
end STLC3
