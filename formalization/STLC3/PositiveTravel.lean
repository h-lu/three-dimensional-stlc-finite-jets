/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveDirection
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

variable {A : κ → ℝ} {D : ℝ → ℝ}

variable {M J : Value tiny} {δ : ℝ}


def priceAt (B : Portion κ n) (r : κ) (x : Place n (Value tiny)) := get (B.payment r) x
def firstAt (B : Portion κ n) (r : κ) (x : Place n (Value tiny)) := get (B.signal r 0) x
def fare (B : Portion κ n) (D : ℝ → ℝ) := along tiny (B.ζ D)

lemma first_zero (B : Portion κ n) (x : Place n (Value tiny)) : B.firstAt B.E x = 0 := by
  change along tiny (fun s => (B.slot x.slot).Z (B.Y B.E) (B.d B.E) 0 (Sheet.path x.frac s)) = 0
  rw [Slot.Z_zero]
  exact along_eq.mpr (Eventually.of_forall fun _ => Point.ref_zero _)

namespace Limits
variable (h : B.Limits m A D)
include h

lemma smooth (i : Fin n) (r : κ) : Slot.Smooth (B.payment r i) := by
  have g := h.segments i
  filter_upwards [g.all.filter_mono tiny_le,(g.fields (B.d r) (g.analytic r)).filter_mono tiny_le]
    with s hs he v hv
  exact ((hs _ hv).pay (he _ hv)).differentiableAt

lemma slope (r : κ) (x : Place n (Value tiny))
    (hp : ∀ i, B.priceAt i x ≲ₐ M) (hf : ∀ i, B.firstAt i x ≲ₐ M) (hd : B.fare D ≲ₐ M) :
    get (fun i => (B.slot i).slope (B.payment r i)) x ≲ₐ M := by
  obtain ⟨C,_,he⟩ := (h.segments x.slot).pay_bound r
  have hh := Slot.limited (p := fun s => (B.slot x.slot).slope (B.payment r x.slot) (s,x.frac s))
    (q := fun s => (B.slot x.slot).allowance (B.Y r) (B.d r) D (s,x.frac s)) (C := C)
    (((he.filter_mono tiny_le).and x.inside).mono fun _ hs => hs.1 _ hs.2)
  simp only [Slot.allowance,Slot.balance,along_add,along_abs] at hh
  exact hh.trans ((((Dominated.abs_left.mpr (hp r)).add (Dominated.abs_left.mpr (hf r))).add
    (Dominated.abs_left.mpr (hf (B.l x.slot)))).add ((Dominated.abs_left.mpr (hp B.E)).add hd))

lemma travel (r : κ) (hxy : x ≤ y)
    (hp : ∀ z ∈ Icc x y, ∀ i, B.priceAt i z ≲ₐ M)
    (hf : ∀ z ∈ Icc x y, ∀ i, B.firstAt i z ≲ₐ M) (hd : B.fare D ≲ₐ M) :
    B.priceAt r y - B.priceAt r x ≲ₐ B.T*M := by
  refine Place.pieces hxy (fun a b => B.priceAt r b - B.priceAt r a ≲ₐ B.T*M) ?_ ?_ ?_
  · intro a ha b hb hab he
    have p := Place.range hab he
    have hi := Icc_subset_Icc ha.1 hb.2
    have hh := p.difference (h.positive.duration _) (h.smooth a.slot r)
      (Profile.restrict_get (P := fun v => v ≲ₐ M)
        (f := fun i => (B.slot i).slope (B.payment r i)) hab he
        (fun z hz => h.slope r z (hp z (hi hz)) (hf z (hi hz)) hd)) p.start p.stop
    have hw := h.positive.span hab
    rw [B.time_diff he] at hw
    have hy : B.priceAt r b = observe b.frac (B.payment r a.slot) :=
      Place.read _ he.symm b.along_frac.symm
    rw [hy]
    exact hh.trans (hw.mul_right _)
  · intro a _ b _ he
    have he' : B.priceAt r a = B.priceAt r b :=
      h.positive.same_switch (f := B.payment r) (h.connected.mono fun _ hs => hs.payment r) he
    rw [he',sub_self]
    exact no_size _
  intro a b c _ _ ha hb
  simpa only [sub_add_sub_cancel] using hb.add ha

end Limits
end Portion
end Transport
end STLC3
