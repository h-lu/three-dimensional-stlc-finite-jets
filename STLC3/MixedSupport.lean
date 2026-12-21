/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MixBound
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

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

namespace MixBound
variable {N : Axis} (h : MixBound X N L p η ε)
include h

lemma single (i : Label m) : -ε ≤ N (X.vertex i p) + η * |L (X.vertex i p)| := by
  simpa [blend] using h i i 1 (right_mem_Icc.mpr zero_le_one)

lemma bridge (hi : 0 < L (X.vertex i p)) (hj : L (X.vertex j p) < 0) :
    (-ε-N (X.vertex i p)) / L (X.vertex i p) ≤ (-ε-N (X.vertex j p)) / L (X.vertex j p) := by
  let x := L (X.vertex i p)
  let y := L (X.vertex j p)
  have hd : 0 < x-y := sub_pos.mpr (hj.trans hi)
  let e := -y/(x-y)
  have he : e ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (neg_nonneg.mpr hj.le) hd.le,
    (div_le_one hd).mpr (by change 0 < x at hi; linarith only [hi])⟩
  have hz : L (blend e (X.vertex i p) (X.vertex j p)) = 0 := by
    simp only [blend,map_add,map_smul,smul_eq_mul]
    change e*x+(1-e)*y = 0
    unfold e
    field_simp
    ring
  have hh := h i j e he
  rw [hz,abs_zero,mul_zero,add_zero,blend,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  have hu := mul_le_mul_of_nonneg_right hh hd.le
  rw [add_mul,mul_assoc,mul_assoc,mul_left_comm] at hu
  have h₁ : e*(x-y) = -y := div_mul_cancel₀ _ hd.ne'
  have h₂ : (1-e)*(x-y) = x := by rw [sub_mul,one_mul,h₁]; ring
  rw [h₁,mul_left_comm,h₂] at hu
  rw [div_le_iff₀ hi,div_mul_eq_mul_div,le_div_iff_of_neg hj]
  unfold x y at hu
  linarith only [hu]

theorem support (hη : 0 < η) :
    ∃ c : ℝ, |c| ≤ η ∧ ∀ i, -ε ≤ N (X.vertex i p) + c*L (X.vertex i p) := by
  let f := fun i => (-ε-N (X.vertex i p)) / L (X.vertex i p)
  let S := insert (-η) (f '' {i | 0 < L (X.vertex i p)})
  have h₁ : η ∈ upperBounds S := by
    rintro z (hz|⟨i,hi,rfl⟩)
    · rw [hz]
      linarith only [hη]
    have hh := h.single i
    rw [abs_of_pos hi] at hh
    exact (div_le_iff₀ hi).mpr (by linarith only [hh])
  have hs : (-η) ∈ S := mem_insert _ _
  refine ⟨sSup S,abs_le.mpr ⟨le_csSup ⟨_,h₁⟩ hs,csSup_le ⟨_,hs⟩ h₁⟩,?_⟩
  intro i
  rcases lt_trichotomy 0 (L (X.vertex i p)) with hi|hi|hi
  · have hh := (div_le_iff₀ hi).mp (le_csSup (s := S) ⟨_,h₁⟩
      (show f i ∈ S from .inr ⟨i,hi,rfl⟩))
    linarith only [hh]
  · simpa [← hi] using h.single i
  have hh : f i ∈ upperBounds S := by
    rintro z (hz|⟨j,hj,rfl⟩)
    · rw [hz]
      have hm := h.single i
      rw [abs_of_neg hi] at hm
      exact (le_div_iff_of_neg hi).mpr (by linarith only [hm])
    exact h.bridge hj hi
  have hu := (le_div_iff_of_neg hi).mp (csSup_le ⟨_,hs⟩ hh)
  linarith only [hu]

end MixBound


end Cut
end System
end STLC3
