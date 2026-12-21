/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BudgetMove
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

variable {G : (ℝ × ℝ) × ℝ → ℝ} {M : ℝ × ℝ → ℝ}

abbrev BandPoint := (ℝ × ℝ) × ℝ


lemma band_id (hh : Immediate H.over Prod.snd) :
    (Scale.Normal.extension hh.normal).Tuple (fun x : BandPoint => x) := by
  let L := Scale.Normal.extension hh.normal
  have hk : L.Contains H.over := fun _ h => Base.factor _ h
  have ht : L.known Prod.snd := by
    obtain ⟨z,hz⟩ := hh.start
    have hz' : L.known z := hh.normal (hh.atlas.coord ⟨z,hz⟩)
    obtain ⟨_,c,s,hc,hs,_,he⟩ := hz
    exact L.congr (L.add (hk hc) (L.mul (hk hs) hz')) (he.mono fun _ hx => hx.symm)
  have hp : L.Tuple Prod.fst := fun e => hk ((field one).pull_known H.proj
    (((param regular.point).prod ((field one).tuple_scalar (radius one))) e))
  exact hp.prod (L.tuple_scalar ht)

lemma band_strict (hh : Immediate H.over Prod.snd)
    (hg : (Scale.Normal.extension hh.normal).known G) (hp : ∀ᶠ p in H.band, 0 < G p) :
    ∃ n : ℕ, ∀ᶠ p in H.band, p.1.2^n < G p := by
  rcases hg with he|⟨m,u,⟨⟨M,hM,hM'⟩,hm⟩,_,⟨r,hr,hu⟩,he⟩
  · obtain ⟨p,hp,he⟩ := (hp.and he).exists
    exact (hp.ne' he).elim
  have hp' : ∀ᶠ z in H.band, 0 < u z := by
    filter_upwards [hp,hm,he] with z hz hm he
    rw [he] at hz
    exact pos_of_mul_pos_right hz hm.le
  have hr' : 0 < r := lt_of_le_of_ne
    (le_of_tendsto_of_tendsto tendsto_const_nhds hu (hp'.mono fun _ h => h.le)) hr.symm
  have hpos := H.band_pos hM ((hm.and hM').mono fun _ hx => hx.1.trans_eq hx.2.symm)
  obtain ⟨d,k,hk⟩ := positive_laurent hM hpos
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/d)
  have hq : ∀ᶠ x in Radius.corner, x.2^n / M x < r/2 :=
    eventually_curry_iff.mpr (hk.mono fun _ h => (h.narrow hn).eventually_lt_const (half_pos hr'))
  refine ⟨n,?_⟩
  filter_upwards [H.proj.eventually hq,hm,he,hM',hu.eventually_const_lt (half_lt_self hr')]
    with z hq hm he hM hu
  rw [he,mul_comm]
  apply (div_lt_iff₀ hm).mp
  rw [← hM]
  exact hq.trans hu

lemma band_fixed_rel (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {P : BandPoint → Prop} (hp : Rel P) :
    (∀ᶠ z in H.band, P z) ∨ ∀ᶠ z in H.band, ¬P z := by
  obtain ⟨b,hb⟩ := hp _ (band_id (H.band_immediate ha hc))
  by_cases h : b
  · exact Or.inl (hb.mono fun _ he => he.mpr h)
  exact Or.inr (hb.mono fun _ he => fun h' => h (he.mp h'))

/-- Any strictly positive tame witness exists with one power margin
on a whole strip. This does not require a closed parameter domain. -/
theorem band_witness (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {P : BandPoint × ℝ → Prop} (hp : Rel P)
    (he : ∃ᶠ z in H.band, ∃ y : ℝ, 0 < y ∧ P (z,y)) :
    ∃ n : ℕ, ∀ᶠ z in H.band, ∃ y, z.1.2^n < y ∧ P (z,y) := by
  have h := H.band_immediate ha hc
  obtain ⟨G,hg,hh⟩ := (((Func.const 0).lt Func.snd).and hp).select (band_id h) he
  obtain ⟨n,hn⟩ := band_strict h hg.scalar (hh.mono fun _ hx => hx.1)
  exact ⟨n,(hn.and hh).mono fun z hz => ⟨G z,hz.1,hz.2.2⟩⟩


end ContactSequence

end Study
end System
end STLC3
