/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandRelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {A : f.Scene b α μ R k} {j' y : Fin n}

namespace Blowup
variable {Z : h.Blowup A C w l r t L p}
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode

namespace Band
variable (R₀ : Z.Band c e T)
include R₀


lemma tail (hj : h.Present c e j) (hk : h.Present c e j') (he : j < j')
    (ha : Z.active j) (hb : Z.active j') (hs : ∀ y ∈ Icc j j', Z.active y → Z.route T y d) :
    Z.trail d (Z.point j 1) (Z.point j' 1) := by
  let P := fun u v : Fin n =>
    Z.active u → Z.active v → Z.trail d (Z.point u 1) (Z.point v 1)
  suffices P j j' from this ha hb
  refine interval_induction P j j' ?_ he
  intro u v hu hv huv ih h₁ h₂
  have hl := R₀.mid hj hk hu h₁
  have hr := R₀.mid hj hk hv h₂
  by_cases hd : ∃ z ∈ Ioo u v, Z.active z
  · obtain ⟨z,hz,hh⟩ := hd
    have hm := R₀.mid hl hr (Ioo_subset_Icc_self hz) hh
    have hw := right_mem_Icc.mpr (zero_le_one (α := ℝ))
    exact ((ih z hz).1 h₁ hh).trans ((ih z hz).2 hh h₂) R₀.reg
      (R₀.mem _ hl _ hw) (R₀.mem _ hm _ hw) (R₀.mem _ hr _ hw)
  have J := R₀.jump hl hr huv h₁ h₂ hd
  have hv' : Z.point u 1 = Z.point v 0 := J.linked.reading _ _
  rw [hv']
  exact (hs _ hv h₂).trail

lemma path (hj : h.Present c e j) (hk : h.Present c e j') (he : j ≤ j')
    (ha : Z.active j) (hb : Z.active j') (hs : ∀ y ∈ Icc j j', Z.active y → Z.route T y d) :
    Z.trail d (Z.point j 0) (Z.point j' 1) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := (hs j (left_mem_Icc.mpr he) ha).trail
  rcases he.eq_or_lt with rfl|he
  · exact ht
  exact ht.trans (R₀.tail hj hk he ha hb hs) R₀.reg
    (R₀.mem _ hj _ h₀) (R₀.mem _ hj _ h₁) (R₀.mem _ hk _ h₁)

lemma trails (hj : h.Present c e j) (hk : h.Present c e j') (he : j ≤ j')
    (ha : Z.active j) (hb : Z.active j') (hf : Z.Even j j') :
    Z.trail (i j) (Z.point j 0) (Z.point j' 1) ∧
    Z.trail (i j') (Z.point j 0) (Z.point j' 1) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := R₀.route hj ha
  have h₂ := R₀.route hk hb
  refine ⟨R₀.path hj hk he ha hb ?_,R₀.path hj hk he ha hb ?_⟩
  · intro u hu h'
    have hp := R₀.mid hj hk hu h'
    exact R₀.other hp h' ((R₀.relay hj hp hu.1 ha h' (hf.sub le_rfl hu.2)).mp h₁.sol.1)
      (R₀.mem _ hj _ h₀) (h₁.sol.2 _ h₀)
  intro u hu h'
  have hp := R₀.mid hj hk hu h'
  exact R₀.other hp h' ((R₀.relay hp hk hu.2 h' hb (hf.sub hu.1 le_rfl)).mpr h₂.sol.1)
    (R₀.mem _ hk _ h₀) (h₂.sol.2 _ h₀)

end Band
end Blowup
end Node
end Hierarchy.Family

end STLC3
