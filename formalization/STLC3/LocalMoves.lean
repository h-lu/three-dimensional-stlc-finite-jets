/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Reserved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Cut
variable {m n k : ℕ} {X : System m} {Z : Axis} {μ s t r : ℝ} {x y : State}
    {M N U V : Move}
namespace Move

/-- A move defined on a neighborhood of the origin has an exact model
there. Its behavior outside the neighborhood is immaterial. -/
def LocalModel (M : Move) (X : System m) (Z : Axis) : Prop :=
  ∃ U : Move, ∃ r : ℝ, 0 < r ∧ U.Valid X Z ∧ M.LocalEq U r

def Increasing (M : Move) : Prop :=
  ∀ ⦃s t : ℝ⦄ ⦃x y : State⦄, s ≤ t → M (s,x,y) → M (t,x,y)

lemma LocalModel.bound (h : M.LocalModel X Z) : ∃ R C r, M.Bound X Z R C r := by
  obtain ⟨U,d,hd,hu,he⟩ := h
  obtain ⟨R,C,r,hr⟩ := hu.local_bound
  have hh := hr.mono (le_refl R) (le_refl C) (lt_min hd hr.rad) (min_le_right d r)
  refine ⟨_,_,_,hh.congr ?_⟩
  intro t x y ht hx
  exact (he ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ (hx.trans (min_le_left _ _))).symm

lemma LocalModel.choose (h : M.LocalModel X Z) (h' : N.LocalModel X Z) :
    (M.choose N).LocalModel X Z := by
  obtain ⟨U,d,hd,hu,he⟩ := h
  obtain ⟨V,r,hr,hv,hf⟩ := h'
  refine ⟨_,_,lt_min hd hr,hu.choose hv,?_⟩
  intro t x y ht hx
  exact or_congr (he ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ (hx.trans (min_le_left _ _)))
    (hf ⟨ht.1,ht.2.trans (min_le_right _ _)⟩ (hx.trans (min_le_right _ _)))

lemma LocalModel.seq (h : M.LocalModel X Z) (h' : N.LocalModel X Z) :
    (M.seq N).LocalModel X Z := by
  obtain ⟨U,d,hd,hu,he⟩ := h
  obtain ⟨V,r,hr,hv,hf⟩ := h'
  obtain ⟨_,C,b,hb⟩ := hu.local_bound
  have hc := hb.pos
  let a := min (min d b) (min r (r/(C+1)))
  have ha : 0 < a := lt_min (lt_min hd hb.rad) (lt_min hr (by positivity))
  have hd' : a ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hb' : a ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hr' : a ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hl : a * (C+1) ≤ r := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨_,a,ha,hu.seq hv,?_⟩
  intro t x y ht hx
  apply exists_congr
  intro z
  have hz := he (y := z) ⟨ht.1,ht.2.trans hd'⟩ (hx.trans hd')
  refine (and_congr_left' hz).trans (and_congr_right ?_)
  intro hu'
  have h₁ := hb.dist ⟨ht.1,ht.2.trans hb'⟩ (hx.trans hb') hu'
  have h₂ : ‖z‖ ≤ r := by
    linarith only [hx,hl,h₁,norm_le_norm_sub_add z x,mul_le_mul_of_nonneg_left ht.2 hc.le]
  exact hf ⟨ht.1,ht.2.trans hr'⟩ h₂

lemma LocalModel.many (h : M.LocalModel X Z) (k : ℕ) :
    (M.many k).LocalModel X Z := by
  induction k with
  | zero => exact ⟨still,1,one_pos,still_valid X Z,fun _ _ => Iff.rfl⟩
  | succ _ ih => exact h.seq ih

lemma Increasing.many (h : M.Increasing) (k : ℕ) : (M.many k).Increasing := by
  intro s t x y ht
  induction k generalizing x with
  | zero => exact id
  | succ k ih =>
    rintro ⟨z,hu,hv⟩
    exact ⟨z,h ht hu,ih hv⟩

end Move
end System
end STLC3
