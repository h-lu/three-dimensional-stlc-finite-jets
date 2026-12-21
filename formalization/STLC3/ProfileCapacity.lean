/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileDuo
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

namespace Duo
variable {D : Duo X}

lemma factor {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (h : a ≤ y) :
    ∃ ρ ∈ UnitTime, y*ρ^2 = a := by
  rcases hy.eq_or_lt with he|hp
  · subst y
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [zero_mul]; exact le_antisymm ha h⟩
  have hh := div_nonneg ha hy
  refine ⟨Real.sqrt (a/y),⟨Real.sqrt_nonneg _,?_⟩,?_⟩
  · exact (Real.sqrt_le_one.mpr ((div_le_one hp).mpr h))
  rw [Real.sq_sqrt hh,mul_div_cancel₀ a hp.ne']

def coeff (D : Duo X) (M : Pattern) (x : State) (τ : ℝ) (p : Parameters M × ℝ × ℝ) :=
  (D.formula M).capped.weight p τ x

lemma coeff_at {p : M.Space} (hp : p ∈ M.domain) {l : ℝ}
    (hρ : ρ ∈ UnitTime) (hb : b ∈ UnitTime) (hs : s ∈ UnitTime) :
    atTime (D.coeff M x τ ((p,ρ,b),l,ρ)) false s =
      τ*l*D.capacity x*ρ^2*M.value (p,s)^2 ∧
    atTime (D.coeff M x τ ((p,ρ,b),l,ρ)) true s = τ*l*b^2 := by
  have hbox : (p,ρ,b) ∈ (D.formula M).box := ⟨hp,hρ,hb⟩
  obtain ⟨hl,hr⟩ := (D.formula M).regular _ hbox
  simp only [coeff,Motion.atTime,projIcc_of_mem _ hs,Formula.cap_eq,Profile.free,Pi.smul_apply,
    Pi.add_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,square_value hl,
    square_value hr,smul_eq_mul]
  cases he : D.fast <;> simp [formula,capacity,he] <;> ring

theorem arrange (hM : M.Writes f w) (hw : 0 < w) (hK : 1 ≤ K)
    (ht : K*w ≤ τ) (hs : 0 ≤ c*σ) (hc : c*σ ≤ K*D.capacity x) (hb : b = 0 ∨ b = 1) :
    ∃ p ∈ (D.formula M).capped.box, ∀ s ∈ UnitTime, ∀ y : State,
      Remove.drive X D.fields (D.coeff M x τ p) s y =
        (w*b) • X.velocity D.v y + (w*(c*f (w*s))*σ) • X.velocity D.u y := by
  have hk := zero_lt_one.trans_le hK
  have ht' := (mul_pos hk hw).trans_le ht
  obtain ⟨ρ,hρ,he⟩ := factor hs (mul_nonneg hk.le (D.capacity_nn x)) hc
  obtain ⟨β,hβ,he'⟩ := factor (a := b) (by rcases hb with rfl|rfl <;> norm_num)
    hk.le (by rcases hb with rfl|rfl <;> linarith)
  obtain ⟨p,hp,hf⟩ := hM
  let l := K*w/τ
  have hl : l ∈ UnitTime := ⟨div_nonneg (mul_pos hk hw).le ht'.le,(div_le_one ht').mpr ht⟩
  refine ⟨((p,ρ,β),l,ρ),⟨⟨hp,hρ,hβ⟩,hl,abs_le.mp (by rw [abs_of_nonneg hρ.1]; exact hρ.2)⟩,?_⟩
  intro s h y
  obtain ⟨h₁,h₂⟩ := coeff_at (D := D) (x := x) (τ := τ) (l := l) hp hρ hβ h
  have h₃ : τ*l = K*w := mul_div_cancel₀ _ ht'.ne'
  rw [Remove.drive,Fintype.sum_bool,h₁,h₂,h₃,hf s h]
  change (_ : ℝ) • X.velocity D.v y + (_ : ℝ) • X.velocity D.u y = _
  rw [show K*w*β^2 = w*b by rw [← he']; ring,
    show K*w*D.capacity x*ρ^2*M.value (p,s)^2 = w*(c*M.value (p,s)^2)*σ by
      calc
        _ = w*(K*D.capacity x*ρ^2)*M.value (p,s)^2 := by ring
        _ = _ := by rw [he]; ring]

end Duo
end Comparison
end STLC3
