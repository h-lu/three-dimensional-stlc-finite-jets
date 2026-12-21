/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GridExtension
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
variable {H : ContactSequence A} {i l n d : ℕ} {c : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : (E × ℝ) × ℝ → ℝ} {K : ℝ}

def smallLip (B : (E × ℝ) × ℝ → ℝ) (x : E) :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    SecantBound (fun z => B ((x,r),z)) (Icc (-b) b) (1/4)

lemma diff_limit (H : ContactSequence A) (hl : l ≤ n) (δ : ℝ)
    (h : (H.k i:ℝ) < H.k l + δ) :
    Tendsto (fun r => r^δ*|H.P n r - H.P l r|/r^(H.k i:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rcases hl.eq_or_lt with rfl|hl
  · simp
  have ht := lower_exponent (H.lead hl) (by linarith only [h] : (H.k i:ℝ)-δ < H.k l)
  have he := ht.abs
  rw [abs_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos hr _),Real.rpow_sub hr,
    div_div_eq_mul_div,mul_comm (r^δ)]

/-- A fixed finite reference sum suffices for linearizing all later
approximants to every order on the increasing list. -/
theorem Bounded.approximate (h : H.Bounded) (hb : Func B) (m : ℕ) :
    ∃ l : ℕ, m ≤ l ∧ ∀ x : E, smallLip B x →
      ∃ c : ℝ, |c| ≤ 1/4 ∧ ∀ n, l ≤ n → ∀ i : ℕ, Tendsto (fun r =>
        (B ((x,r),H.P n r) - B ((x,r),H.P l r) - c*(H.P n r-H.P l r))/r^(H.k i:ℝ))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨s,δ,hδ,he⟩ := h.linear hb (by norm_num : (0:ℝ) ≤ 1/4)
  obtain ⟨l,hl,hl'⟩ := h.near (by exact_mod_cast hδ : (0:ℝ) < δ) (max (s+1) m)
  have hs := (le_max_left ..).trans hl
  refine ⟨l,(le_max_right ..).trans hl,?_⟩
  intro x hx
  obtain ⟨c,hc,hh⟩ := he x hx
  refine ⟨c,hc,?_⟩
  intro n hn i
  refine squeeze_zero_norm' ?_ (H.diff_limit hn _ (hl' i))
  filter_upwards [H.near_strip hs,H.near_strip (hs.trans hn),hh,self_mem_nhdsWithin]
    with r h₁ h₂ hr hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact div_le_div_of_nonneg_right (hr _ h₂ _ h₁) (Real.rpow_pos_of_pos hp _).le

lemma on_grid (H : ContactSequence A) (hb : Func B) (l : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, OnGrid d (fun r => B ((x,r),H.P l r)) := by
  obtain ⟨g,hg,_,he⟩ := (H.puiseux l).tame
  have hh := hb.comp (Func.id.prod (hg.comp Func.snd))
  obtain ⟨d,hd,_,hs⟩ := uniform hh
  refine ⟨d,hd,?_⟩
  intro x
  have hh : OnGrid d (fun r => B ((x,r),g r)) := by
    rcases hs x with h|⟨_,_,h⟩
    · exact (OnGrid.zero d).congr hd (h.mono fun _ h => h.symm)
    exact h.onGrid
  apply hh.congr hd
  filter_upwards [he,self_mem_nhdsWithin] with r hr hp
  rw [hr _ (right_mem_Icc.mpr (show 0 < r from hp).le)]

end ContactSequence

end Study
end System
end STLC3
