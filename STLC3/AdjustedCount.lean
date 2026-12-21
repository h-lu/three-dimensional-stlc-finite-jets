/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AdjustedSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}

variable {κ : Type} {l : ι → κ} {D : Set κ} {x y z a b : ι}


variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w₀ : κ → R} {δ : R} {E : κ}

open Scale
variable {K L M H J : R} {Q₀ : ι → R} {c : κ → R} {p q : ι} {r t : R}

namespace Tape
variable {B : Tape ι κ R}


variable {f : ι → R}

namespace Adjusted
variable (h : B.Adjusted f)
include h


omit [IsStrictOrderedRing R] in
lemma pos' (u : ι) : 0 < (B.tune f).speed u := by rw [tune_speed]; exact h.velocity u

lemma price' (u : ι) : B.ξ/B.speed u ≲ₐ B.ξ/(B.tune f).speed u := by
  have ha := (h.pos' u).ne'
  have hb := (h.moving u).ne'
  have he := (h.near u).1.mul_right (B.ξ/((B.tune f).speed u*B.speed u))
  convert he using 1 <;> field_simp

lemma shift' (hu : u ≤ v) (hs : Single B.l u v) (hh : 0 ≤ H) (hj : 0 ≤ J) (hk : 0 ≤ K)
    (hH : ∀ x ∈ Icc u v, B.size x ≲ₐ H) (hJ : ∀ x ∈ Icc u v, B.P x ≲ₐ J)
    (hK : ∀ x ∈ Icc u v, B.Y (B.l x) x ≲ₐ K) :
    B.S v - B.S u ≲ₐ B.T * (H + (K + B.ξ/(B.tune f).speed u + J)/B.σ) := by
  have hp := div_nonneg h.pos.le (h.pos' u).le
  have he := (first hk hp).add ((h.price' u).trans (last hk hp))
  have ht := add_nonneg hk hp
  have hz := (he.trans (first ht hj)).add (last ht hj)
  have hq := hz.mul_right B.σ⁻¹
  simp only [← div_eq_mul_inv] at hq
  have hl := div_nonneg (add_nonneg ht hj) h.unit.le
  exact (h.shift u v hu hs H J K hh hj hk hH hJ hK).trans
    (((first hh hl).add (hq.trans (last hh hl))).mul_left _)

lemma regular : (B.tune f).Regular where
  letters := h.letters
  peaks := h.peaks
  pmax := h.pmax
  active := h.active
  pos := h.pos
  unit := h.unit
  upper := h.upper
  short := h.short
  nn := h.nn
  ref := h.reference
  bounded i x := (h.similar i x).1.trans (h.bounded i x)
  moving := h.pos'
  low x hx := (h.near x).1.trans (h.low x hx)
  high x hx := (h.high x hx).trans (h.near x).2
  mass := h.mass
  mono := h.mono
  joint := h.joint
  spread i _ _ _ hx _ hy := h.variation i hx hy
  stable _ _ hu hs := h.stable' hu hs
  travel u v hu hs := (h.travel u v hu hs).trans (h.near u).2
  change := h.change
  order u v hs := by
    obtain ⟨h₁,h₂⟩ := h.order u v hs
    refine ⟨fun he => ?_,h₂⟩
    obtain ⟨hv,hu,hw⟩ := h₁ he
    exact ⟨hv,hu.trans ((sq_mono (h.near u).2).mul_right _),
      hw.trans ((sq_mono (h.near v).2).mul_right _)⟩
  pivot := h.pivot
  zero := h.zero
  value x := by rw [tune_speed]; exact h.value x
  integral := h.integral
  shift _ _ hu hs _ _ _ hh hj hk hH hJ hK := h.shift' hu hs hh hj hk hH hJ hK

end Adjusted

variable {Ω : Type} {U : Ultrafilter Ω} {d : ℕ}

def Ribbon.tune {B : Tape ι κ (Value U)} (r : Ribbon B d) (f : ι → Value U) :
    Ribbon (B.tune f) d :=
  ⟨r.τ,r.α,r.g,r.C,r.e,r.Z,r.mono,r.full,r.span,r.coef,r.pay,r.mass,
    r.load,r.first,r.next,r.base,r.second⟩

/-- The same bound with the value estimate in the moving convention. -/
theorem adjusted_count (k d : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ {Ω : Type} {U : Ultrafilter Ω} {ι : Type} [LinearOrder ι] {κ : Type} [Fintype κ]
      (B : Tape ι κ (Value U)) (f : ι → Value U), Fintype.card κ = k →
      B.Adjusted f → Ribbon B d → ¬ Blocks univ N B.block := by
  obtain ⟨N,hN,he⟩ := ribbon_count k d
  exact ⟨N,hN,fun B f hk hr R => he (B.tune f) hk hr.regular (R.tune f)⟩

end Tape
end IntervalChain
end STLC3
