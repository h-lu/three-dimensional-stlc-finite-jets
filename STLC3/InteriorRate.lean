/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InteriorOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}

namespace ArcRate
variable (h : ArcRate f p)
include h


lemma inner (hd : ∀ w ∈ Ioo (0:ℝ) 1, p w ≪ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) : p u ≪ₐ M := by
  rw [← h.rate _ hu]
  apply interior_small (f := fractionDr f) (fun _ hw => analytic_eval (h.an _ hw).fderiv analyticAt_const) _ hu
  intro z hz
  rw [h.rate _ (Ioo_subset_Icc_self hz)]
  exact hd _ hz

lemma inner_small (hd : ∀ w ∈ Ioo (0:ℝ) 1, p w ≪ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    arc f u - arc f v ≪ₐ M := h.small (fun _ hw => h.inner hd hw) hu hv

lemma inner_bound (hd : ∀ w ∈ Ioo (0:ℝ) 1, p w ≲ₐ M)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    arc f u - arc f v ≲ₐ M := by
  by_contra hn
  exact unit_of_ne (by intro he; rw [he] at hn; exact hn (no_size _))
    (h.inner_small (fun _ hw => (hd _ hw).faint (smaller hn)) hu hv)

lemma middle (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N)
    (hp : ∀ w ∈ Icc (0:ℝ) 1, 0 < arc f w) (hu : u ∈ Ioo (0:ℝ) 1) :
    N ≲ₐ arc f u := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hv := Ioo_subset_Icc_self hu
  rcases lt_trichotomy 0 N with hn|hn|hn
  · have he := h.traverse hd h₀ hv hu.1
    have hh := he.pos (mul_pos (scalar_pos.mpr (sub_pos.mpr hu.1)) hn)
    exact ((scalar_factor (sub_ne_zero.mpr hu.1.ne') _).2.trans he.lower).trans
      (below hh.le (sub_le_self _ (hp _ h₀).le))
  · rw [← hn]; exact no_size _
  have he := h.displacement hd h₁ hv hu.2.ne
  have hl : scalar tiny (u-1) < 0 := along_lt.mpr (Eventually.of_forall fun _ => sub_neg.mpr hu.2)
  have hh := he.pos (mul_pos_of_neg_of_neg hl hn)
  exact ((scalar_factor (sub_ne_zero.mpr hu.2.ne) _).2.trans he.lower).trans
    (below hh.le (sub_le_self _ (hp _ h₁).le))

lemma full (hd : ∀ w ∈ Icc (0:ℝ) 1, p w ∼ₐ N)
    (hp : ∀ w ∈ Icc (0:ℝ) 1, 0 < arc f w)
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    arc f v ≲ₐ arc f u :=
  add_diff ((h.bound (fun _ hw => (hd _ hw).upper) hv (Ioo_subset_Icc_self hu)).trans
    (h.middle hd hp hu)) (same _)

end ArcRate
end Taylor

end STLC3
