/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionIntegral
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

section Endpoints
variable (B : Portion κ n) (i : Fin n) (v : ℝ)

def site := (B.slot i).atArc (fun _ => v)
def active := (B.slot i).active (fun _ => v)
def speed := (B.site i v).a (B.active i v)
def height := (B.site i v).S (B.active i v)
def bracket (i j : Fin n) := (B.site i 1).pair (B.active i 1) (B.active j 0)

end Endpoints

namespace Geometry
variable (h : B.Geometry m)
include h

lemma bounds (i : Fin n) (hv : v ∈ Icc (0:ℝ) 1) :
    (B.slot i).Bounds (fun _ => v) :=
  (h.checked i).bounds _ (one.const _) (Eventually.of_forall fun _ => hv)

lemma speed_pos (i : Fin n) (hv : v ∈ Icc (0:ℝ) 1) :
    0 < B.speed i v := (h.bounds i hv).positive

lemma matched (hij : i.val+1 = j.val) :
    ∀ᶠ s in tiny, (B.site i 1).B s = (B.site j 0).B s :=
  h.connected.mono fun _ hs => (hs _ _ hij).2

lemma active_next (hij : i.val+1 = j.val) :
    (B.site i 1).Active (B.active j 0) := by
  have hg : (B.site j 0).Active (B.active j 0) := (h.bounds j (left_mem_Icc.mpr zero_le_one)).active
  have ha : (B.site i 1).a (B.active j 0) = (B.site j 0).a (B.active j 0) :=
    along_eq.mpr ((h.matched hij).mono fun s he => congrArg (fun A => Point.a A (B.active j 0 s)) he)
  have hb : (B.site i 1).b (B.active j 0) = (B.site j 0).b (B.active j 0) :=
    along_eq.mpr ((h.matched hij).mono fun s he => congrArg (fun A => Point.b A (B.active j 0 s)) he)
  have hv : (B.site i 1).val (B.active j 0) = (B.site j 0).val (B.active j 0) :=
    along_eq.mpr ((h.matched hij).mono fun s he => congrArg (fun A => Point.val A (B.active j 0 s)) he)
  have hd : (B.site i 1).change (B.active j 0) = (B.site j 0).change (B.active j 0) :=
    along_eq.mpr ((h.matched hij).mono fun s he => congrArg (fun A => Point.change A (B.active j 0 s)) he)
  refine ⟨⟨?_,?_,hg.derivative⟩,?_,?_,?_⟩
  · rw [ha]; exact hg.first
  · rw [hb]; exact hg.second
  · rw [ha]; exact hg.moving
  · rw [hv]; exact hg.price
  · rw [hd]; exact hg.rate

lemma switch (hij : i.val+1 = j.val) :
    B.bracket i j - B.speed i 1 * B.speed j 0 * (B.height j 0 - B.height i 1)
      ≲ₐ along tiny B.ξ := by
  have ha : (B.site i 1).a (B.active j 0) = B.speed j 0 :=
    along_eq.mpr ((h.matched hij).mono fun s he => congrArg (fun A => Point.a A (B.active j 0 s)) he)
  have hs : (B.site i 1).S (B.active j 0) = B.height j 0 :=
    along_eq.mpr ((h.matched hij).mono fun s he => congrArg (fun A => Point.S A (B.active j 0 s)) he)
  rw [← ha,← hs]
  exact (h.bounds i (right_mem_Icc.mpr zero_le_one)).switch (h.active_next hij)

end Geometry

namespace Profile
variable (H : B.Profile m)

lemma speed_read (he : x.pos = Scale.scalar tiny v) : H.tape.speed x = B.speed x.slot v :=
  Place.read (B.coeff (B.label x)) rfl he

lemma S_read (he : x.pos = Scale.scalar tiny v) : H.tape.S x = B.height x.slot v :=
  Place.read (fun i => (B.slot i).S) rfl he

end Profile
end Portion
end Transport
end STLC3
