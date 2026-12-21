/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionWeights
public import STLC3.AbsoluteChain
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

/-- On a real interval, G is a monotone majorant of σ|S| + |P|,
e is ξ/σ, and α is the nonnegative shift aStar/σ. -/
structure Driven (Z : ℕ → ℝ → E) (d : ℕ) (α G : ℝ → ℝ) (C e a b : ℝ) : Prop where
  le : a ≤ b
  pos : 0 ≤ C
  nn : 0 ≤ e
  alpha : IntervalIntegrable α volume a b
  an : 0 ≤ᵐ[volume.restrict (Icc a b)] α
  mono : MonotoneOn G (Icc a b)
  base : ∀ t ∈ Icc a b, 0 ≤ G t
  regular : ∀ j < d, AbsolutelyContinuousOnInterval (Z j) a b
  stop : Z d = 0
  rate : ∀ j < d, ∀ᵐ t ∂volume.restrict (Icc a b), ∃ y,
    HasDerivAt (Z j) y t ∧ ∀ L : ℝ, (∀ k ≤ j, ‖Z k t‖ ≤ L) →
      ‖y-α t • Z (j+1) t‖ ≤ C*(L+α t*G t+e)

def penalty (C e a b A U : ℝ) := C*(A*U+(b-a)*e)

namespace Driven
variable (h : Driven Z d α G C e a b)
include h

lemma mass : 0 ≤ ∫ x in a..b, α x :=
  intervalIntegral.integral_nonneg_of_ae_restrict h.le h.an

lemma cost : 0 ≤ penalty C e a b (∫ x in a..b, α x) (G b) :=
  mul_nonneg h.pos (add_nonneg (mul_nonneg h.mass (h.base b (right_mem_Icc.mpr h.le)))
    (mul_nonneg (sub_nonneg.mpr h.le) h.nn))

lemma subinterval {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    Driven Z d α G C e x y := by
  have hs := Icc_subset_Icc hx hy
  have hm : uIcc x y ⊆ uIcc a b := by simpa only [uIcc_of_le hxy,uIcc_of_le h.le]
  have ht := Measure.restrict_mono (μ := volume) hs le_rfl
  exact ⟨hxy,h.pos,h.nn,h.alpha.mono_set hm,ae_mono ht h.an,
    h.mono.mono hs,fun _ hx => h.base _ (hs hx),
    fun _ hi => (h.regular _ hi).mono hm,h.stop,
    fun _ hi => ae_mono ht (h.rate _ hi)⟩

lemma weighted (hL : 0 < L) :
    Differential Z d α (fun t => C*(1+α t*L))
      (fun t => G t/L + e) a b := by
  have hl := hL.le
  refine ⟨h.alpha,((intervalIntegrable_const (c := (1:ℝ))).add
    (h.alpha.mul_const _)).const_mul _,?_,h.regular,h.stop,?_⟩
  · filter_upwards [h.an] with t ht
    exact ⟨ht,mul_nonneg h.pos (add_nonneg zero_le_one (mul_nonneg ht hl))⟩
  intro j hj
  filter_upwards [h.rate _ hj,h.an,ae_restrict_mem measurableSet_Icc] with t ht hn hi
  obtain ⟨y,hy,he⟩ := ht
  refine ⟨y,hy,fun K hk => (he K hk).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.pos
  have hK := (norm_nonneg _).trans (hk j le_rfl)
  have hg := h.base t hi
  have hp : 0 ≤ α t := hn
  have hs : 0 ≤ e := h.nn
  have hh : α t*L*(G t/L) = α t*G t := by field_simp
  linarith [mul_nonneg (mul_nonneg hp hl) (add_nonneg hK hs),div_nonneg hg hl]

lemma weight_int (L : ℝ) : (∫ t in a..b, C*(1+α t*L)) =
    C*((b-a)+(∫ t in a..b, α t)*L) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (h.alpha.mul_const _),
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,smul_eq_mul,mul_one]

end Driven

namespace Driven
variable {Y : ℕ → ℝ → ℝ} (h : Driven Y d α G C e a b)
include h

lemma triangular :
    Triangular (clock a b α) (fun i => restrict a b (Y i)) d (C*(b-a))
      (penalty C e a b (∫ t in a..b, α t) (G b)) := by
  refine ⟨ac_bounded h.le h.regular,?_,?_⟩
  · ext t
    simp [restrict,h.stop]
  intro i hi L _ hL
  have hr : IntervalIntegrable (fun t => C*(L+α t*G b+e)) volume a b :=
    ((intervalIntegrable_const.add (h.alpha.mul_const _)).add
      intervalIntegrable_const).const_mul _
  refine Link.of_ae h.alpha h.an (h.regular _ hi) hr ?_ ?_
  · filter_upwards [h.rate _ hi,h.an,ae_restrict_mem measurableSet_Icc] with t ht ha hh
    obtain ⟨y,hy,he⟩ := ht
    rw [hy.deriv]
    have hu := he L (fun k hk => by
      simpa only [Real.norm_eq_abs,restrict] using hL k hk ⟨t,hh⟩)
    rw [Real.norm_eq_abs,smul_eq_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (h.mono hh (right_mem_Icc.mpr h.le) hh.2) ha) _) _) h.pos)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_const.add (h.alpha.mul_const _))
      intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_add intervalIntegrable_const (h.alpha.mul_const _),
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,
    smul_eq_mul,smul_eq_mul,penalty]
  exact le_of_eq (by ring)

end Driven
end IntervalChain
end STLC3
