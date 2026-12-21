/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LegCover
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

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}


/-- Limit of a scalar coordinate in a specified transverse scale. -/
def Rate (f : ℝ → ℝ) (β c : ℝ) :=
  Tendsto (fun y => f y/y^β) (𝓝[>] (0:ℝ)) (𝓝 c)

namespace Rate

lemma unique (h : Rate f β c) (h' : Rate f β d) : c = d :=
  tendsto_nhds_unique h h'

lemma lower (h : Rate f β c) (ha : a < β) : Rate f a 0 := by
  have ht := h.mul (power_zero (sub_pos.mpr ha))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.rpow_sub (show 0 < y from hy)]
  exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos hy β).ne'

lemma weaken (h : Rate f β c) (ha : a ≤ β) : ∃ d, Rate f a d := by
  rcases ha.eq_or_lt with rfl | h'
  · exact ⟨_,h⟩
  exact ⟨_,h.lower h'⟩

lemma one_iff : Rate f 1 c ↔ Tendsto (fun y => f y/y) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  simp only [Rate,Real.rpow_one]

lemma of_known (hf : one.known f) (h : Rate f 1 0) :
    Vanishes f ∨ ∃ β c : ℝ, 1 < β ∧ c ≠ 0 ∧ Rate f β c := by
  rcases series hf with hv | ⟨d,k,hl⟩
  · exact .inl hv
  obtain ⟨c,hc,he⟩ := hl.scaled
  let b := (k:ℝ)/d
  have hb : Rate f b c := he
  refine .inr ⟨b,c,?_,hc,hb⟩
  by_contra! hn
  rcases hn.eq_or_lt with hn|hn
  · rw [hn] at hb; exact hc (hb.unique h)
  exact hc (hb.unique (h.lower hn))

lemma zero_of_vanishes (hf : Vanishes f) (β : ℝ) : Rate f β 0 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hf] with y hy
  rw [hy,zero_div]

lemma above (h : Rate f β c) (h₁ : ∀ᶠ y in 𝓝[>] (0:ℝ), y^l ≤ |f y|) : β < (l:ℝ)+1 := by
  by_contra! hn
  have hh := (h.lower (show (l:ℝ) < β by linarith)).abs
  rw [abs_zero] at hh
  obtain ⟨y,h₂,h₁,hy⟩ := ((hh.eventually_lt_const one_pos).and
    (h₁.and eventually_mem_nhdsWithin)).exists
  rw [Real.rpow_natCast,abs_div,abs_of_pos (pow_pos hy _),div_lt_one (pow_pos hy _)] at h₂
  exact h₂.not_ge h₁

theorem common {N : ℕ} {G : ℕ → ℝ → ℝ}
    (hk : ∀ i ≤ N, one.known (G i)) (hs : ∀ i ≤ N, Rate (G i) 1 0)
    (hf : one.known f) (h : Rate f 1 0)
    (h₁ : ∀ᶠ y in 𝓝[>] (0:ℝ), y^l ≤ |f y|) :
    ∃ β c : ℝ, ∃ C : ℕ → ℝ, 1 < β ∧ β < (l:ℝ)+1 ∧ Rate f β c ∧
      (∀ i ≤ N, Rate (G i) β (C i)) ∧ (c ≠ 0 ∨ ∃ i ≤ N, C i ≠ 0) := by
  rcases of_known hf h with hv|⟨b,d,hb,hd,hb'⟩
  · obtain ⟨y,he,hg,hy⟩ := (hv.and (h₁.and eventually_mem_nhdsWithin)).exists
    rw [he,abs_zero] at hg
    exact ((pow_pos hy _).not_ge hg).elim
  have hc (i : ℕ) : ∃ a c : ℝ, 1 < a ∧ (i ≤ N → Rate (G i) a c) ∧
      (a < b → i ≤ N ∧ c ≠ 0) := by
    by_cases hi : i ≤ N
    · rcases of_known (hk i hi) (hs i hi) with hv|⟨e,u,he,hu,hq⟩
      · exact ⟨b,0,hb,fun _ => zero_of_vanishes hv _,fun e => (lt_irrefl _ e).elim⟩
      exact ⟨e,u,he,fun _ => hq,fun _ => ⟨hi,hu⟩⟩
    exact ⟨b,0,hb,fun h => (hi h).elim,fun e => (lt_irrefl _ e).elim⟩
  choose a c ha using hc
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image (Finset.range (N+1)) a
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let β := min b (a i)
  have hβ : 1 < β := lt_min hb (ha i).1
  have hβ' : β ≤ b := min_le_left _ _
  obtain ⟨u,hu⟩ := hb'.weaken hβ'
  have he (j : ℕ) : ∃ w, j ≤ N → Rate (G j) β w := by
    by_cases hj : j ≤ N
    · obtain ⟨w,hw⟩ := ((ha j).2.1 hj).weaken
        ((min_le_right b (a i)).trans (hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose C hC using he
  refine ⟨β,u,C,hβ,hβ'.trans_lt (hb'.above h₁),hu,hC,?_⟩
  rcases le_or_gt b (a i) with he|he
  · have hh : β = b := min_eq_left he
    rw [hh] at hu
    exact .inl ((hu.unique hb').trans_ne hd)
  have hh : β = a i := min_eq_right he.le
  obtain ⟨hi,hc⟩ := (ha i).2.2 he
  have hu' := hC i hi
  rw [hh] at hu'
  exact .inr ⟨i,hi,(hu'.unique ((ha i).2.1 hi)).trans_ne hc⟩

end Rate

end Cut
end System
end STLC3
