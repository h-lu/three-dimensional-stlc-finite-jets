/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActiveDuration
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {J : BandPoint × E → ℝ}

lemma band_zero (H : ContactSequence A) : Tendsto id H.band (𝓝 0) :=
  ((H.band_eps.mono_right nhdsWithin_le_nhds).prodMk_nhds
    (H.band_rad.mono_right nhdsWithin_le_nhds)).prodMk_nhds H.band_height

def Close (H : ContactSequence A) (K : Set E) (J : BandPoint × E → ℝ) :=
  ∀ k : ℕ, ∃ᶠ i in atTop, ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ),
    ∃ p ∈ K, J (((t,r),H.U i r),p) ≤ r^k

variable [FiniteDimensional ℝ E]

lemma Close.exact (h : H.Close K J) (ha : A.Valid X) (hc : A.Divided)
    (hk : IsCompact K) (hp : Rel (· ∈ K)) (hj : Func J)
    (hf : ∀ᶠ z in 𝓝 (0:BandPoint), ContinuousOn (fun p => J (z,p)) K) :
    ∀ᶠ z in H.band, ∃ p ∈ K, J (z,p) ≤ 0 := by
  by_contra hn
  have hr : Rel (fun z : BandPoint × ℝ => ∀ p ∈ K, z.2 ≤ J (z.1,p)) := by
    have q := Func.fst (E := BandPoint × ℝ) (F := E)
    exact ((hp.comp Func.snd).imp ((Func.snd.comp q).le
      (hj.comp ((Func.fst.comp q).prod Func.snd)))).univ
  have he : ∃ᶠ z in H.band, ∃ y : ℝ, 0 < y ∧ ∀ p ∈ K, y ≤ J (z,p) := by
    intro hh
    apply hn
    filter_upwards [hh,H.band_zero.eventually hf] with z hz hj
    by_contra he
    rcases K.eq_empty_or_nonempty with h|h
    · exact hz ⟨1,one_pos,by simp [h]⟩
    obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn h hj
    exact hz ⟨J (z,p),lt_of_not_ge (fun h => he ⟨p,hp,h⟩),fun _ h => hm h⟩
  obtain ⟨n,hn⟩ := H.band_witness ha hc hr he
  obtain ⟨i,hi,hh⟩ := ((h n).and_eventually (on_U hn)).exists
  obtain ⟨t,ht,hh⟩ := (hi.and_eventually hh).exists
  obtain ⟨r,⟨p,hp,h⟩,y,hy,he⟩ := (ht.and_eventually hh).exists
  exact hy.not_ge ((he p hp).trans h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Close.replace {G : BandPoint × E → ℝ} (h : H.Close K J)
    (he : ∀ᶠ z in 𝓝 (0:BandPoint), ∀ p ∈ K, J (z,p) = G (z,p)) :
    H.Close K G := by
  intro k
  apply ((h k).and_eventually (on_U (H.band_zero.eventually he))).mono
  intro i hi
  apply (hi.1.and_eventually hi.2).mono
  intro t ht
  apply (ht.1.and_eventually ht.2).mono
  rintro r ⟨⟨p,hp,h⟩,he⟩
  exact ⟨p,hp,(he p hp).symm.trans_le h⟩


end ContactSequence

end Study
end System
end STLC3
