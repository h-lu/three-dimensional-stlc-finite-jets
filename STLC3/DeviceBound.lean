/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Device
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

namespace Device
variable {D : Device E ι} {M : System.Move} {hv : ∀ i, InCube (v i)}

theorem cost (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) (Z : Axis) :
    ∃ C r, (D.relation hv X).Bound X Z 0 C r := by
  obtain ⟨A,hA,ha⟩ := D.bound
  obtain ⟨K,s,hK,hs,hb⟩ := uniform_delta hv X
  have hu : ∀ᶠ z in 𝓝 (0:ℝ × State), (∀ p ∈ D.box, ‖D.weight p z.1 z.2‖ < s) ∧
      (∀ p ∈ D.box, Nonnegative (D.weight p z.1 z.2) → ∃ T ≤ budget (D.weight p z.1 z.2),
        X.Route Z 0 z.2 (D.run hv X p z.1 z.2) T 0 0) ∧
      ‖z.2‖ < s ∧ ‖z.2‖ ≤ 1 ∧ path hv X (0,z.2) = System.constantPath z.2 := by
    have hf := (continuousAt_fst (p := (0:Coeff ι × State))).norm.tendsto
    have hg := (continuousAt_snd (p := (0:ℝ × State))).tendsto
    exact (D.small (hf.eventually_lt_const (by simpa using hs))).and
      ((D.small (route hv X Z 0)).and ((hg.norm.eventually_lt_const (by simpa using hs)).and
        ((hg.norm.eventually_le_const (by simp)).and (hg.eventually (idle hv X)))))
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp hu
  have hit {t : ℝ} (ht : t ∈ Icc 0 r) {x : State} (hx : ‖x‖ ≤ r) := hu
    (show (t,x) ∈ Metric.closedBall 0 r from by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht.1]
      exact max_le ht.2 hx)
  let C := max 1 (max (Fintype.card ι*(2*A)) (K*(3*A)))
  have h₁ : (Fintype.card ι:ℝ)*(2*A) ≤ C := le_max_of_le_right (le_max_left _ _)
  have h₂ : K*(3*A) ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C,r,le_max_left _ _,hr,?_,?_,?_⟩
  · rintro t x y ht hx ⟨p,hp,hy⟩
    dsimp only at hy
    subst y
    obtain ⟨_,h,_,hx',_⟩ := hit ht hx
    obtain ⟨τ,hτ,he⟩ := h p hp (nonnegative_weights (D.positive p hp).1 (D.positive p hp).2 ht.1 x)
    refine ⟨τ,0,he,?_⟩
    rw [add_zero]
    refine hτ.trans ((mul_le_mul_of_nonneg_left (weight_le (ha _ hp) ht.1 hx')
      (Nat.cast_nonneg (α := ℝ) _)).trans ?_)
    rw [mul_comm t,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ ht.1
  · rintro t x y ht hx ⟨p,hp,hy⟩
    dsimp only at hy
    subst y
    obtain ⟨h,_,hx₁,hx₂,he⟩ := hit ht hx
    have hm := hb (h p hp) (by simpa using hs : ‖(0:Coeff ι)‖ < s) hx₁ hx₁
    dsimp only at hm hx₂ he
    simp only [delta,he,sub_self,sub_zero,norm_zero,mul_zero,add_zero] at hm
    refine ((path hv X (D.weight p t x,x) - System.constantPath x).norm_coe_le_norm finish).trans
      (hm.trans ?_)
    refine (mul_le_mul_of_nonneg_left (weight_le (ha _ hp) ht.1 hx₂) hK.le).trans ?_
    rw [mul_comm t,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (by linarith : 2*A ≤ 3*A) hK.le).trans h₂) ht.1
  rintro t x y ht hx ⟨p,hp,hy⟩
  dsimp only at hy
  subst y
  intro x' hx'
  refine ⟨D.run hv X p t x',⟨p,hp,rfl⟩,?_⟩
  obtain ⟨h,_,hx₁,_,_⟩ := hit ht hx
  obtain ⟨h',_,hx₁',hx₂',_⟩ := hit ht hx'
  have hm := hb (h' p hp) (h p hp) hx₁' hx₁
  dsimp only at hm hx₂'
  change ‖(D.run hv X p t x' - D.run hv X p t x)-(x'-x)‖ ≤ _
  rw [show (D.run hv X p t x' - D.run hv X p t x)-(x'-x) =
    (D.run hv X p t x'-x')-(D.run hv X p t x-x) by abel]
  refine ((delta hv X (D.weight p t x') x' - delta hv X (D.weight p t x) x).norm_coe_le_norm
    finish).trans (hm.trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add (weight_lip (ha _ hp).2 ht.1 x' x)
    (mul_le_mul_of_nonneg_right (weight_le (ha _ hp) ht.1 hx₂') (norm_nonneg _))) hK.le).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ ht.1) (norm_nonneg _))

end Device
end Motion
end STLC3
