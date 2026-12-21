/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

variable {ε : ℝ} {l : ℝ → ℝ}

def gainAt (A : Study) (l : ℝ → ℝ) (t p q : ℝ) := A.value t p q (l p) (l q)

lemma gainAt_flip (A : Study) (l : ℝ → ℝ) (t p q : ℝ) :
    A.flip.gainAt (fun x => -l x) t q p = A.gainAt l t p q := A.value_flip ..

lemma Blocked.step (hb : A.Blocked f g ε) (h : A.Range X R C b r)
    (hε : ε ∈ Ioc 0 r) (hl : Between f g l)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q < ε) (ht : 0 ≤ t)
    (hz : |l p| ≤ r) (hw : |l q| ≤ r) (hg : 0 < A.gainAt l t p q) :
    ε*(q-p) < t*q := by
  have hq' := hp.trans_lt hpq
  let d := (q-p)/q
  have hd : d ∈ Ioc (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hpq) hq',
    (div_le_iff₀ hq').mpr (by linarith)⟩
  have he : (1-d)*q = p := by unfold d; field_simp; ring
  by_contra! hh
  have hh' : t ≤ ε*d := by rw [show ε*d = ε*(q-p)/q by unfold d; ring]; exact (le_div_iff₀ hq').mpr hh
  have hu := hb q ⟨hq',hq⟩ d hd l hl
  rw [outward,he] at hu
  have htime : ε*d ∈ Icc 0 r := ⟨ht.trans hh',(mul_le_of_le_one_right hε.1.le hd.2).trans hε.2⟩
  exact hg.not_ge ((h.mono htime ⟨ht,hh'⟩ ⟨hp,hpq.le.trans (hq.le.trans hε.2)⟩
    ⟨hq'.le,hq.le.trans hε.2⟩ hz hw).trans hu)

def Slow (A : Study) (f g : ℝ → ℝ) (ε : ℝ) :=
  ∀ l, Between f g l → ∀ p ∈ Ico 0 ε, ∀ q ∈ Ico 0 ε, ∀ t ∈ Ico 0 (ε/3),
    0 < A.gainAt l t p q → 0 < t ∧ 0 < p ∧ 0 < q ∧
      ε*|p-q| ≤ t*max p q ∧ p ≤ 2*q ∧ q ≤ 2*p

lemma nearby {p q ε t : ℝ} (hq : 0 < q) (ht : t ∈ Ico 0 (ε/3))
    (hpq : ε*(q-p) < t*q) (hp : p < q) : 0 < t ∧ 0 < p ∧ q ≤ 2*p := by
  have he : 0 < ε := by linarith [ht.1,ht.2]
  have ht' := pos_of_mul_pos_left ((mul_pos he (sub_pos.mpr hp)).trans hpq) hq.le
  have hh : ε*(q-p) < ε/3*q := hpq.trans (mul_lt_mul_of_pos_right ht.2 hq)
  have hu : q-p < q/3 := (mul_lt_mul_iff_right₀ he).mp (by linarith)
  exact ⟨ht',by linarith,by linarith⟩

theorem slow_of_blocked (h : A.Range X R C b r) (hf : Puiseux f) (hg : Puiseux g)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall)
    (hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), A.Blocked f g ε)
    (hl : ∀ᶠ ε in 𝓝[>] (0:ℝ), A.flip.Blocked (fun p => -g p) (fun p => -f p) ε) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A.Slow f g ε := by
  obtain ⟨η,hη,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.no_zero ho hX hfail)
  filter_upwards [hu,hl,Ioo_mem_nhdsGT hη,Ioo_mem_nhdsGT h.radius,small_height hf h.radius,
    small_height hg h.radius] with ε hu hl hη hε h₁ h₂ l hlike p hp q hq t ht hj
  have hz (s) (hs : s ∈ Ico 0 ε) : |l s| ≤ r :=
    hlike.bound (h₁ s ⟨hs.1,hs.2.le⟩) (h₂ s ⟨hs.1,hs.2.le⟩)
  have ht' : t < ε := by linarith only [ht.1,ht.2]
  rcases lt_trichotomy p q with hpq|hpq|hpq
  · have hh := hu.step h ⟨hε.1,hε.2.le⟩ hlike hp.1 hpq hq.2 ht.1 (hz _ hp) (hz _ hq) hj
    obtain ⟨ht',hp',hh'⟩ := nearby (hp.1.trans_lt hpq) ht hh hpq
    rw [abs_of_neg (sub_neg.mpr hpq),neg_sub,max_eq_right hpq.le]
    exact ⟨ht',hp',hp'.trans hpq,hh.le,by linarith,hh'⟩
  · subst q
    have ht₀ : 0 < t := by
      rcases ht.1.eq_or_lt with he|he
      · rw [← he,gainAt] at hj
        have hp' : p ∈ Icc 0 r := ⟨hp.1,hp.2.le.trans hε.2.le⟩
        have hh := (h.value_bound (left_mem_Icc.mpr h.radius.le) hp' hp' (hz _ hp) (hz _ hp)).2
        simp at hh
        exact (hj.not_ge hh).elim
      exact he
    have hp' : 0 < p := by
      rcases hp.1.eq_or_lt with hh|hh
      · rw [← hh,gainAt,hlike.zero hf hg] at hj
        exact (hj.not_ge (he ⟨ht₀,ht'.trans hη.2⟩)).elim
      exact hh
    refine ⟨ht₀,hp',hp',?_,by linarith,by linarith⟩
    simpa using (mul_nonneg ht₀.le hp'.le)
  have hh := hl.step h.flip ⟨hε.1,hε.2.le⟩ hlike.flip hq.1 hpq hp.2 ht.1
    (by simpa using hz _ hq) (by simpa using hz _ hp) (by rwa [gainAt_flip])
  obtain ⟨ht',hq',hh'⟩ := nearby (hq.1.trans_lt hpq) ht hh hpq
  rw [abs_of_pos (sub_pos.mpr hpq),max_eq_left hpq.le]
  exact ⟨ht',hq'.trans hpq,hq',hh.le,hh',by linarith⟩

theorem Neutral.slow (hn : A.Neutral f) (ha : A.Valid X) (hf : Puiseux f)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A.Slow f f ε := by
  obtain ⟨_,_,_,_,hh⟩ := ha.range
  exact slow_of_blocked hh hf hf ho hX hfail (single_blocked hn.1) (single_blocked hn.2)

theorem interval_slow (ha : A.Valid X) (hf : Puiseux f) (hg : Puiseux g)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall)
    (hfg : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < g s) (hu : ¬A.Upper g) (hl : ¬A.Lower f) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A.Slow f g ε := by
  obtain ⟨_,_,_,_,hh⟩ := ha.range
  exact slow_of_blocked hh hf hg ho hX hfail (blocked ha hf hg hfg hu)
    (blocked ha.flip hg.neg hf.neg (hfg.mono fun _ h => neg_lt_neg h) hl)

end Study
end System
end STLC3
