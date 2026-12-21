/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CrossingGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

variable {S U : ℝ → Set State}

/-- All endpoints from an independent source family have nonpositive
gain to the center. The center can range over the whole strip. -/
theorem from_front (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hs : X.Front A.frame.Z R S) (hp : 0 < a) :
    ∀ᶠ z in H.band, ∀ x ∈ S z.1.1, A.frame.gain a x (centre A z) ≤ 0 := by
  obtain ⟨P,hp',he⟩ := hs.tame
  have hh : Rel (fun z : BandPoint => ∀ x, P (z.1.1,x) → A.frame.gain a x (centre A z) ≤ 0) := by
    have u := Func.fst (E := BandPoint) (F := State)
    have hv := (A.frame.gain_func a).comp (Func.snd.prod ((centre_func A).comp u))
    exact ((hp'.comp ((Func.fst.comp (Func.fst.comp u)).prod Func.snd)).imp
      (hv.le (Func.const 0))).univ
  rcases H.band_fixed_rel ha hc hh with hh|hh
  · filter_upwards [hh,H.band_eps.eventually he] with z hz ht x hx
    exact hz x ((ht x).mp hx)
  obtain ⟨i,hi⟩ := (on_D hh).exists
  obtain ⟨_,hm⟩ := (H.lower i).marked ha (H.puiseuxD i)
  obtain ⟨U,hu,hv⟩ := front_cover (A := A) hm (H.puiseuxD i)
  obtain ⟨t,ht,he,ht',hp⟩ := (hi.and (he.and
    ((hs.compare hu ho hX hfail hp).and eventually_mem_nhdsWithin))).exists
  obtain ⟨r,hr,hv⟩ := (ht.and (hv t hp)).exists
  exact (hr fun x hx => ht' x ((he x).mpr hx) _ hv).elim

theorem to_front (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hs : X.opposite.Front (-A.frame.Z) R S) (hp : 0 < a) :
    ∀ᶠ z in H.band, ∀ x ∈ S z.1.1, A.frame.gain a (centre A z) x ≤ 0 := by
  obtain ⟨P,hp',he⟩ := hs.tame
  have hh : Rel (fun z : BandPoint => ∀ x, P (z.1.1,x) → A.frame.gain a (centre A z) x ≤ 0) := by
    have u := Func.fst (E := BandPoint) (F := State)
    have hv := (A.frame.gain_func a).comp (((centre_func A).comp u).prod Func.snd)
    exact ((hp'.comp ((Func.fst.comp (Func.fst.comp u)).prod Func.snd)).imp
      (hv.le (Func.const 0))).univ
  rcases H.band_fixed_rel ha hc hh with hh|hh
  · filter_upwards [hh,H.band_eps.eventually he] with z hz ht x hx
    exact hz x ((ht x).mp hx)
  obtain ⟨i,hi⟩ := (on_U hh).exists
  obtain ⟨_,hm⟩ := (H.upper i).marked ha (H.puiseuxU i)
  obtain ⟨U,hu,hv⟩ := front_cover (A := A) hm (H.puiseuxU i)
  obtain ⟨t,ht,he,ht',hp⟩ := (hi.and (he.and
    ((hu.compare hs ho hX hfail hp).and eventually_mem_nhdsWithin))).exists
  obtain ⟨r,hr,hv⟩ := (ht.and (hv t hp)).exists
  exact (hr fun x hx => ht' _ hv x ((he x).mpr hx)).elim


end ContactSequence

end Study
end System
end STLC3
