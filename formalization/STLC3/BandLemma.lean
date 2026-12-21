/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandSeries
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

variable {N : ℕ}

def Inside (H : ContactSequence A) (n : ℕ) (f : ℝ → ℝ) (N : ℕ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w : ℝ, |w| ≤ 2 → f r + r^N*w ∈ H.strip n r

lemma inside_of_close (hn : (H.mid n:ℝ) < N)
    (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), |f r-H.P (n+1) r| ≤ r^N) : H.Inside n f N := by
  filter_upwards [hf,power_lt hn 3,self_mem_nhdsWithin] with r hf hp hr w hw
  change 0 < r at hr
  rw [Real.rpow_natCast] at hp
  apply mem_strip.mpr
  rw [add_sub_right_comm]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (pow_pos hr _)]
  linarith only [hf,hp,mul_le_mul_of_nonneg_left hw (pow_nonneg hr.le N)]

lemma inside_tail (H : ContactSequence A) (hn : (H.mid n:ℝ) < N) (hi : n < i) :
    H.Inside n (H.P i) N := by
  obtain ⟨K,hK,he⟩ := H.P_tail hi
  have h₁ : (H.mid n:ℝ) < H.k (n+1) := by exact_mod_cast H.mid_lt n
  filter_upwards [power_lt hn 4,power_lt h₁ (2*K),Ioo_mem_nhdsGT one_pos]
    with r hp hq hr w hw
  rw [Real.rpow_natCast] at hp
  apply mem_strip.mpr
  rw [add_sub_right_comm]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (pow_pos hr.1 _)]
  linarith only [he r ⟨hr.1,hr.2.le⟩,hp,hq,mul_le_mul_of_nonneg_left hw (pow_nonneg hr.1.le N)]

def zoom (G : (ℝ × ℝ) × ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (N : ℕ) (y : ℝ × ℝ) :=
  G ((ε,y.1),f y.1 + y.1^N*y.2)

theorem PreparedBand.series (h : H.PreparedBand G) :
    ∃ (n : ℕ) (B : ℝ) (j : ℚ), (j:ℝ) ≤ B ∧
      ∀ N : ℕ, B < N → ∀ f, one.known f → H.Inside n f N →
        ∀ᶠ ε in 𝓝[>] (0:ℝ), BandSeries (zoom G ε f N) j := by
  obtain ⟨E,_,_,_,p,b,U,M,C,S,hp,ht,hU,hU',hm,hc,hs,hpos,hw,he⟩ := h
  obtain ⟨d,k,hk⟩ := positive_laurent hm (hpos.mono fun _ h => h.1)
  obtain ⟨a,l,hl⟩ := positive_laurent hs (hpos.mono fun _ h => h.2)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.eventually_analyticAt.and (hU.continuousAt.eventually_ne hU'))
  have hQ := ((ht.comp H.proj).prodMk_nhds hw).eventually (closedBall_mem_nhds _ hδ)
  obtain ⟨n,hn⟩ := he.and hQ
  let j : ℚ := (k:ℚ)/d
  refine ⟨n,max (j:ℝ) ((l:ℝ)/a),j,le_max_left _ _,?_⟩
  intro N hN f hf hi
  filter_upwards [eventually_curry_iff.mp hn,fibre_tuple hp,fibre_scalar hc,fibre_scalar hs,
    hk,hl] with ε hε hp hc hs hk hl
  let u := fun r => (p (ε,r),(f r-C (ε,r))/S (ε,r))
  have hu : one.Tuple u := hp.prod (one.tuple_scalar (one.div (one.sub hf hc) hs))
  have hi' : ∀ᶠ r in 𝓝[>] (0:ℝ), u r ∈ closedBall (b,0) δ := by
    filter_upwards [hε,hi] with r hε hi
    have hz := hi 0 (by norm_num)
    rw [mul_zero,add_zero] at hz
    exact (hε (f r) hz).2
  obtain ⟨b',hb,hb'⟩ := one_limit hu (isCompact_closedBall _ _) hi'
  obtain ⟨hU,hU'⟩ := hδ' hb
  refine series_window hu hb' (one.div (one.pow Radius.identity N) hs)
    (hl.narrow ((le_max_right _ _).trans_lt hN)) hU hU' hk ?_
  filter_upwards [hi,hε] with r hi he w hw
  rw [zoom,(he _ (hi w hw)).1]
  dsimp only [u,id_eq]
  ring_nf



def ZeroWindow (V : ℝ × ℝ → ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w, |w| ≤ 2 → V (r,w) = 0

/-- The band lemma with a scalar budget. The admissible precision is
chosen before the centre, which can be any sufficiently accurate germ. -/
theorem band_lemma (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hg : Func G) :
    ∃ (n B : ℕ) (j : ℚ), (j:ℝ) < B ∧ (H.mid n:ℝ) < B ∧
      ∀ N : ℕ, B ≤ N → ∀ f, one.known f → H.Inside n f N →
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ZeroWindow (zoom G ε f N) ∨ BandSeries (zoom G ε f N) j := by
  rcases H.prepare_band ha hc hg with ⟨n,hn⟩|h
  · obtain ⟨B,hB⟩ := exists_nat_gt (max 0 (H.mid n:ℝ))
    refine ⟨n,B,0,by simpa using (le_max_left _ _).trans_lt hB,
      (le_max_right _ _).trans_lt hB,?_⟩
    intro N _ f _ hi
    filter_upwards [eventually_curry_iff.mp hn] with ε he
    exact Or.inl ((he.and hi).mono fun r hr w hw => hr.1 _ (hr.2 w hw))
  obtain ⟨n,C,j,hj,he⟩ := h.series
  obtain ⟨B,hB⟩ := exists_nat_gt (max C (H.mid n:ℝ))
  have hh := (le_max_left _ _).trans_lt hB
  refine ⟨n,B,j,hj.trans_lt hh,(le_max_right _ _).trans_lt hB,?_⟩
  intro N hN f hf hi
  exact (he N (hh.trans_le (Nat.cast_le.mpr hN)) f hf hi).mono fun _ h => Or.inr h

lemma band_fixed (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {V : ℝ × ℝ → ℝ} (hv : Func V) :
    ∃ n B : ℕ, (H.mid n:ℝ) < B ∧ ∀ N : ℕ, B ≤ N → ∀ f, one.known f → H.Inside n f N →
      let g := fun y : ℝ × ℝ => V (y.1, f y.1 + y.1^N*y.2)
      ZeroWindow g ∨ ∃ j, BandSeries g j := by
  obtain ⟨n,B,j,_,hb,he⟩ := H.band_lemma ha hc (hv.comp
    ((Func.snd.comp (Func.fst (E := ℝ × ℝ) (F := ℝ))).prod Func.snd))
  refine ⟨n,B,hb,?_⟩
  intro N hN f hf hi
  obtain ⟨_,h|h⟩ := (he N hN f hf hi).exists
  · exact Or.inl h
  exact Or.inr ⟨j,h⟩

theorem band_floor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hg : Func G) :
    ∃ B : ℕ, ∀ᶠ n in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ z ∈ H.strip n r, G ((ε,r),z) = 0) ∨
      (∀ z ∈ H.strip n r, r^B < |G ((ε,r),z)|) := by
  obtain ⟨n,B,j,hj,hb,he⟩ := H.band_lemma ha hc hg
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop n,(H.grows ha hc).eventually
    (eventually_gt_atTop (B:ℝ))] with i hi hB
  have hm : (B:ℝ) < H.mid i := hB.trans (by exact_mod_cast H.lt_mid i)
  filter_upwards [he B le_rfl _ (H.puiseux (i+1)).known
    (H.inside_tail hb (Nat.lt_succ_of_le hi))] with ε hε
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ w, |w| ≤ 2 → zoom G ε (H.P (i+1)) B (r,w) = 0) ∨
      (∀ w, |w| ≤ 2 → r^B < |zoom G ε (H.P (i+1)) B (r,w)|) := by
    rcases hε with h|h
    · exact h.mono fun _ h => Or.inl h
    exact (h.floor hj).mono fun _ h => Or.inr h
  filter_upwards [hh,Ioo_mem_nhdsGT one_pos] with r hh hr
  have hw (z) (hz : z ∈ H.strip i r) :
      ∃ w : ℝ, |w| ≤ 2 ∧ z = H.P (i+1) r + r^B*w := by
    have hp := pow_pos hr.1 B
    refine ⟨(z-H.P (i+1) r)/r^B,?_,by rw [mul_div_cancel₀ _ hp.ne']; ring⟩
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have h := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hm.le
    rw [Real.rpow_natCast] at h
    exact (mem_strip.mp hz).trans (h.trans (by linarith))
  rcases hh with h|h
  · left
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hw z hz
    exact h _ hw
  right
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hw z hz
  exact h _ hw

end ContactSequence

end Study
end System
end STLC3
