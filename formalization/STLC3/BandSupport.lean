/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopSlope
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

variable {M : Move} {K L δ γ s : ℝ}

/-- At arbitrarily high upper truncations we can vary a loop,
on any fixed positive budget, with a constant independent of r. -/
def Variations (H : ContactSequence A) (M : Move) :=
  ∃ᶠ i in atTop, ∀ t : ℝ, 0 < t → ∃ K, ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∃ a δ, A.Support M t r (H.U i r) a K δ

/-- A fixed budget and an auxiliary inverse accuracy allow the
constant in the Taylor estimate to depend on the truncation. -/
lemma Variations.fixed (h : H.Variations M) (ha : A.Valid X) (hc : A.Divided)
    (hm : Rel M.upto) (ht : 0 < t) :
    ∃ K, 0 < K ∧ ∀ᶠ z in H.band, ∃ a δ, A.Support M t z.1.2 z.2 a K δ := by
  have hp : Rel (fun z : BandPoint => ∃ a δ, A.Support M t z.1.2 z.2 a z.1.1⁻¹ δ) := by
    have p := Func.fst (E := BandPoint × ℝ) (F := ℝ)
    have z := Func.fst.comp p
    have b := Func.fst.comp z
    exact (Support.rel A hm (Func.const t) (Func.snd.comp b) (Func.snd.comp z)
      (Func.snd.comp p) (Func.fst.comp b).inv Func.snd).ex.ex
  have he : ∀ᶠ z in H.band, ∃ a δ, A.Support M t z.1.2 z.2 a z.1.1⁻¹ δ := by
    apply H.eventually_band_of_U ha hc hp
    apply h.mono
    intro i hi
    obtain ⟨K,hK⟩ := hi t ht
    apply Eventually.frequently
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop K)] with ε hε
    apply Eventually.frequently
    filter_upwards [hK] with r hr
    obtain ⟨a,δ,hh⟩ := hr
    exact ⟨_,_,hh.mono le_rfl hε⟩
  obtain ⟨n,hn⟩ := he
  obtain ⟨ε,hε,he⟩ := ((eventually_curry_iff.mp hn).and eventually_mem_nhdsWithin).exists
  exact ⟨ε⁻¹,inv_pos.mpr he,n,eventually_curry_iff.mpr (Eventually.of_forall fun _ => hε)⟩

lemma Variations.radius (h : H.Variations M) (ha : A.Valid X) (hc : A.Divided)
    (hm : Rel M.upto) (ht : 0 < t) :
    ∃ K, 0 < K ∧ ∃ n : ℕ, ∀ᶠ z in H.band, ∃ a δ, z.1.2^n < δ ∧
      A.Support M t z.1.2 z.2 a K δ := by
  obtain ⟨K,hK,hf⟩ := h.fixed ha hc hm ht
  have p := Func.fst (E := BandPoint × ℝ) (F := ℝ)
  have z := Func.fst.comp p
  have hp := (Support.rel A hm (Func.const t) (Func.snd.comp (Func.fst.comp z))
    (Func.snd.comp z) Func.snd (Func.const K) (Func.snd.comp p)).ex
  have he : ∃ᶠ z in H.band, ∃ y, 0 < y ∧ ∃ a, A.Support M t z.1.2 z.2 a K y := by
    apply Eventually.frequently
    filter_upwards [hf] with z hz
    obtain ⟨a,δ,hh⟩ := hz
    exact ⟨_,hh.small,_,hh⟩
  obtain ⟨n,hn⟩ := H.band_witness ha hc hp he
  refine ⟨K,hK,n,?_⟩
  filter_upwards [hn] with z hz
  obtain ⟨δ,hd,a,hh⟩ := hz
  exact ⟨a,δ,hd,hh⟩

lemma Variations.budgets (h : H.Variations M) (ha : A.Valid X) (hc : A.Divided)
    (hm : Rel M.upto) :
    ∃ n : ℕ, ∀ᶠ z in H.band, ∃ a δ, z.1.2^n < δ ∧
      A.Support M z.1.1 z.1.2 z.2 a (z.1.2^n)⁻¹ δ := by
  have p := Func.fst (E := (BandPoint × ℝ) × ℝ) (F := ℝ)
  have q := Func.fst.comp p
  have z := Func.fst.comp q
  have b := Func.fst.comp z
  have hp := (((Func.snd.comp q).le Func.snd).and
    (Support.rel A hm (Func.fst.comp b) (Func.snd.comp b) (Func.snd.comp z)
      (Func.snd.comp p) (Func.snd.comp q).inv Func.snd)).ex.ex
  have he : ∀ᶠ z in H.band, ∃ y, 0 < y ∧ ∃ a δ, y ≤ δ ∧
      A.Support M z.1.1 z.1.2 z.2 a y⁻¹ δ := by
    apply H.eventually_band_of_U ha hc (((Func.const 0).lt Func.snd).and hp).ex
    apply h.mono
    intro i hi
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨K,hK⟩ := hi t ht
    apply Eventually.frequently
    filter_upwards [hK] with r hr
    obtain ⟨a,δ,hh⟩ := hr
    have hs := lt_min hh.small (inv_pos.mpr hh.pos)
    exact ⟨_,hs,a,δ,min_le_left ..,hh.mono le_rfl (by
      simpa only [inv_inv] using inv_anti₀ hs (min_le_right ..))⟩
  obtain ⟨n,hn⟩ := H.band_witness ha hc hp he.frequently
  refine ⟨n,?_⟩
  filter_upwards [hn,H.band_rad.eventually self_mem_nhdsWithin] with z hz hr
  obtain ⟨y,hy,a,δ,hd,hh⟩ := hz
  exact ⟨a,δ,hy.trans_le hd,hh.mono le_rfl (inv_anti₀ (pow_pos hr n) hy.le)⟩


end ContactSequence

end Study
end System
end STLC3
