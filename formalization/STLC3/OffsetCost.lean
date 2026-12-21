/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UniformOffset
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

def horizontal := planar.symm (1,0)

lemma plane_split (F : Frame) (a : ℝ) (q : State) :
    F.P q - Y F q • direction a = T F a q • horizontal := by
  have he : planar (F.P q) = (X₀ F q,Y F q) := rfl
  apply planar.injective
  rw [map_sub,map_smul,map_smul,he,direction,horizontal,planar.apply_symm_apply,
    planar.apply_symm_apply,transverse]
  ext <;> simp [mul_comm]

lemma penalty {l : ℝ → ℝ} (hd : A.dir = direction a) (hη : 0 < η)
    (hh : l (Y A.frame q) ≤ A.frame.Z q +
      η/(1+‖horizontal‖)*‖A.frame.P q-Y A.frame q • A.dir‖) :
    l (Y A.frame q) ≤ A.frame.Z q + η*|T A.frame a q| := by
  rw [hd,plane_split,norm_smul,Real.norm_eq_abs] at hh
  apply hh.trans
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hη.le (abs_nonneg (T A.frame a q))]

lemma offset_budget (k : ℕ) (C R : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (2*r)^(2*(k+2)) * r + R*r*(r^(k+2))^2 + (C*r^(k+2))^2 ≤ r*r^k*r^(k+2) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := ((((hr.const_mul ((2:ℝ)^(2*(k+2)))).add (hr.const_mul R)).add_const (C^2)).mul hr)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos,self_mem_nhdsWithin] with r ht hr
  have hh := mul_le_mul_of_nonneg_right ht (pow_pos hr (2*k+3)).le
  rw [mul_pow (2:ℝ)]
  convert hh using 1 <;> ring

lemma offset_size (k : ℕ) (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u : ℝ, |u| ≤ C*r^(k+2) → r+u ∈ Ioo 0 δ ∩ Ioo 0 (2*r) := by
  have ht := ((powers (Nat.succ_pos k)).mono_right nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const one_pos,Ioo_mem_nhdsGT (half_pos hδ)] with r hu hr u hh
  rw [pow_succ,← mul_assoc] at hh
  have h : C*r^(k+1)*r < r := mul_lt_of_lt_one_left hr.1 hu
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hh.trans_lt h)
  exact ⟨⟨by linarith,by linarith [hr.2]⟩,⟨by linarith,by linarith⟩⟩

lemma graph_normal (F : Frame) (a : ℝ) (q : State) (f : ℝ → ℝ) (r : ℝ) :
    normal F (deriv f r) (q-graph F a f r) =
      F.Z q-f r-deriv f r*(Y F q-r) := by
  rw [normal_apply,graph,map_sub,map_sub,point_Z,point_Y]

lemma offset_cost {l : ℝ → ℝ} (hf : Taylor f) (hC : 0 < C) (hδ : 0 < δ)
    (hh : ∀ᶠ s in 𝓝[>] (0:ℝ), f s-l s < s^(2*(k+2))) (R η : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ q : State, |Y F q-r| ≤ C*r^(k+2) →
      Y F q ∈ Ioo 0 δ ∧
      (l (Y F q) ≤ F.Z q + η*|T F a q| →
        R*(r^(k+2))^2 - r^k*r^(k+2) ≤
          normal F (deriv f r) (q-graph F a f r) + η*|T F a q|) := by
  obtain ⟨d,hd,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.and (Ioo_mem_nhdsGT hδ))
  filter_upwards [offset_budget k C R,offset_size k C hd,hf.uniform k hC,self_mem_nhdsWithin]
    with r hb hs ht hr q hq
  have h₀ := hs _ hq
  have h₁ := ht _ hq
  rw [add_sub_cancel] at h₀ h₁
  obtain ⟨h₂,h₃⟩ := he h₀.1
  refine ⟨h₃,?_⟩
  intro hl
  have h₄ := (mul_le_mul_of_nonneg_left (neg_le_abs _) (le_of_lt hr)).trans h₁
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs] at h₅
  have h₆ := h₂.le.trans (pow_le_pow_left₀ h₃.1.le h₀.2.2.le _)
  rw [graph_normal]
  apply le_of_mul_le_mul_left _ hr
  linarith only [hb,h₄,h₅,mul_le_mul_of_nonneg_left hl (le_of_lt hr),
    mul_le_mul_of_nonneg_left h₆ (le_of_lt hr)]


end Cut
end System
end STLC3
