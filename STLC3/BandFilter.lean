/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadiusModel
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


def band (H : ContactSequence A) : Filter ((ℝ × ℝ) × ℝ) where
  sets := {s | ∃ n, ∀ᶠ x in Radius.corner, ∀ z ∈ H.strip n x.2, (x,z) ∈ s}
  univ_sets := ⟨0,Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n,h⟩ hst
    exact ⟨n,h.mono fun _ hx z hz => hst (hx z hz)⟩
  inter_sets := by
    rintro s t ⟨n,hs⟩ ⟨k,ht⟩
    refine ⟨max n k,?_⟩
    filter_upwards [hs,ht,(snd (𝓝[>] (0:ℝ))).eventually (H.strip_nested (le_max_left n k)),
      (snd (𝓝[>] (0:ℝ))).eventually (H.strip_nested (le_max_right n k))] with x hs ht hn hk z hz
    exact ⟨hs z (hn hz),ht z (hk hz)⟩

instance band_proper (H : ContactSequence A) : NeBot H.band := by
  let := proper one
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in H.band, False := by rw [h]; simp
  obtain ⟨n,hn⟩ := he
  obtain ⟨x,hx,hp⟩ := (hn.and ((snd (𝓝[>] (0:ℝ))).eventually eventually_mem_nhdsWithin)).exists
  exact hx _ (H.center_mem n hp)

lemma proj (H : ContactSequence A) : Tendsto Prod.fst H.band Radius.corner := by
  intro s hs
  exact ⟨0,(show ∀ᶠ x in Radius.corner, x ∈ s from hs).mono fun _ hx _ _ => hx⟩

lemma band_rad (H : ContactSequence A) :
    Tendsto (fun z => z.1.2) H.band (𝓝[>] (0:ℝ)) := (snd (𝓝[>] (0:ℝ))).comp H.proj

lemma band_mem (H : ContactSequence A) (n : ℕ) : ∀ᶠ z in H.band, z.2 ∈ H.strip n z.1.2 :=
  ⟨n,Eventually.of_forall fun _ _ h => h⟩

lemma band_high {P : (ℝ × ℝ) × ℝ → Prop} (h : ∀ᶠ z in H.band, P z) :
    ∀ᶠ n in atTop, ∀ᶠ x in Radius.corner, ∀ z ∈ H.strip n x.2, P (x,z) := by
  obtain ⟨k,hk⟩ := h
  filter_upwards [eventually_ge_atTop k] with n hn
  filter_upwards [hk,(snd (𝓝[>] (0:ℝ))).eventually (H.strip_nested hn)] with x hx he z hz
  exact hx z (he hz)

lemma band_separates (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hm : (field one).known M) :
    ∃ (n N : ℕ), (N:ℝ) < H.mid n ∧
      ∀ᶠ x in Radius.corner, x.2^N < |H.P (n+1) x.2 - M x| := by
  obtain ⟨g,hg,he⟩ := field_model hm
  obtain ⟨N,hN⟩ := H.separates ha hc hg
  obtain ⟨n,hn,hn'⟩ := (((tendsto_add_atTop_nat 1).eventually hN).and
    ((H.grows ha hc).eventually (eventually_gt_atTop (N:ℝ)))).exists
  refine ⟨n,N,hn'.trans (by exact_mod_cast H.lt_mid n),?_⟩
  filter_upwards [he,show ∀ᶠ x in Radius.corner, x.2^N < |H.P (n+1) x.2-g x|
    from eventually_curry_iff.mpr hn] with x hh hh'
  rwa [hh]

abbrev over (H : ContactSequence A) := (field one).pull H.proj


lemma band_immediate (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) :
    Immediate H.over Prod.snd := by
  rintro f ⟨g,hg,he⟩
  obtain ⟨n,N,hN,hh⟩ := H.band_separates ha hc hg
  let D := fun x : ℝ × ℝ => H.P (n+1) x.2 - g x
  have hd : (field one).known D := (field one).sub
    ((H.P_func (n+1) (field one) ((field one).tuple_scalar (radius one))).scalar) hg
  have hp : ∀ᶠ x in Radius.corner, 0 < |D x| := by
    filter_upwards [hh,(snd (𝓝[>] (0:ℝ))).eventually eventually_mem_nhdsWithin] with x hx hx'
    exact (pow_pos (show 0 < x.2 from hx') N).trans hx
  have hl : Tendsto (fun z : (ℝ × ℝ) × ℝ =>
      (z.2-H.P (n+1) z.1.2)/|D z.1|) H.band (𝓝 0) := by
    apply squeeze_zero_norm' _ ((power_zero (sub_pos.mpr hN)).comp H.band_rad)
    filter_upwards [H.band_mem n,H.proj.eventually hh,
      H.band_rad.eventually eventually_mem_nhdsWithin] with z hz hs hpos
    change 0 < z.1.2 at hpos
    change z.1.2 ^ N < |D z.1| at hs
    rw [Real.norm_eq_abs,abs_div,abs_abs,Function.comp_apply,
      Real.rpow_sub hpos,Real.rpow_natCast]
    exact div_le_div₀ (by positivity) (mem_strip.mp hz) (pow_pos hpos _) hs.le
  have hb : ∃ b : ℝ, b ≠ 0 ∧ ∀ᶠ x in Radius.corner, D x/|D x| = b := by
    rcases (field one).dichotomy hd ((field one).const 0) with h|h
    · refine ⟨-1,by norm_num,?_⟩
      filter_upwards [h,hp] with x hx hx'
      have hn := lt_of_le_of_ne hx (abs_pos.mp hx')
      rw [abs_of_neg hn,div_neg,div_self hn.ne]
    refine ⟨1,one_ne_zero,?_⟩
    filter_upwards [h] with x hx
    rw [abs_of_pos hx,div_self hx.ne']
  obtain ⟨b,hb,ht⟩ := hb
  refine ⟨_,b,(field one).pull_known H.proj ((field one).abs hd),H.proj.eventually hp,hb,?_⟩
  have h := hl.add (tendsto_const_nhds (x := b))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [he,H.proj.eventually ht] with z hz hz'
  rw [← hz,← hz']
  simp only [Function.comp_apply,D]
  ring

end ContactSequence

end Study
end System
end STLC3
