/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ColumnVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ℕ → ℝ → E} {α G Q : ℝ → ℝ} {d i : ℕ}
    {a b C e H K L M δ ε η ρ A : ℝ}

variable {κ : Type} [Fintype κ] {f : κ → ℝ → ℝ}
  {Y : κ → ℕ → ℝ → ℝ} {c : κ → ℝ} {x : ℝ}


def bundle (Y : κ → ℕ → ℝ → ℝ) (c : κ → ℝ) (j : ℕ) (t : ℝ) :=
  vec (fun i => Y i j t / c i)

lemma rate_div {y w r t : ℝ} (hr : 0 < r) (ht : r ≤ t) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG : 0 ≤ L) (he : 0 ≤ e) (h : |y-A*w| ≤ C*(M*t + A*L + e)) :
    |y/t - A*(w/t)| ≤ C*(M+A*(L/r)+e/r) := by
  have hp := hr.trans_le ht
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hp]
  refine (div_le_iff₀ hp).mpr (h.trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hh : M*t+A*L+e = M*t+A*(L/r)*r+e/r*r := by field_simp
  rw [hh,add_mul,add_mul]
  exact add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) _) (mul_le_mul_of_nonneg_left ht (by positivity))

theorem driven_bundle [Nonempty κ] (h : ∀ i, Driven (Y i) d α G C e a b)
    (hK : 0 < K) (hc : ∀ i, K ≤ c i) :
    Driven (bundle Y c) d α (fun x => G x/K) (Fintype.card κ*C) (e/K) a b := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have h₀ := h i₀
  refine ⟨h₀.le,mul_nonneg (by positivity) h₀.pos,div_nonneg h₀.nn hK.le,
    h₀.alpha,h₀.an,fun _ hx _ hy hh => div_le_div_of_nonneg_right (h₀.mono hx hy hh) hK.le,
    fun _ hx => div_nonneg (h₀.base _ hx) hK.le,?_,?_,?_⟩
  · intro j hj
    refine ac_vec (f := fun i x => Y i j x / c i) ?_
    intro i
    simpa only [div_eq_mul_inv,mul_comm] using ((h i).regular _ hj).const_mul (c i)⁻¹
  · ext x i
    change Y i d x / c i = 0
    simp [(h i).stop]
  intro j hj
  have hr := eventually_all.mpr (fun i => (h i).rate j hj)
  filter_upwards [hr,h₀.an,ae_restrict_mem measurableSet_Icc] with t ht ha hx
  choose y hy he using ht
  refine ⟨vec (fun i => y i / c i),deriv_vec (f := fun i x => Y i j x / c i)
    (fun i => (hy i).div_const _),?_⟩
  intro M hM
  rw [mul_assoc]
  apply vec_upper
  intro i
  change |y i/c i-α t*(Y i (j+1) t/c i)| ≤ _
  apply rate_div hK (hc i) h₀.pos ha (h₀.base _ hx) h₀.nn
  have hp := hK.trans_le (hc i)
  have hh (k : ℕ) (hk : k ≤ j) : ‖Y i k t‖ ≤ M*c i := by
    have hw : |Y i k t / c i| ≤ M := (vec_coord (bundle Y c k t) i).trans (hM k hk)
    rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp,← Real.norm_eq_abs] at hw
  simpa only [Real.norm_eq_abs,smul_eq_mul] using he i _ hh

end IntervalChain
end STLC3
