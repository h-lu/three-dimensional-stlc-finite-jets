/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpeedEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {a b B A C δ ε : ℝ} {α f g R : ℝ → ℝ} {d : ℕ}


variable {Z : ℕ → ℝ → ℝ}

def peak (a b : ℝ) (g : ℝ → ℝ) := sSup ((fun x => |g x|) '' Icc a b)

lemma peak_le (hab : a ≤ b) (h : ∀ x ∈ Icc a b, |g x| ≤ B) : peak a b g ≤ B :=
  csSup_le ((nonempty_Icc.mpr hab).image _) (by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx)

lemma ac_bounded (hab : a ≤ b)
    (h : ∀ i < d, AbsolutelyContinuousOnInterval (Z i) a b) :
    ∃ N, Bound (fun i => restrict a b (Z i)) d N := by
  have hc (i : Fin d) : ContinuousOn (Z i) (Icc a b) := by
    simpa only [uIcc_of_le hab] using (h i i.isLt).continuousOn
  choose C hC using fun i : Fin d => isCompact_Icc.exists_bound_of_continuousOn (hc i)
  refine ⟨∑ i, |C i|,?_⟩
  intro i hi x
  have he : |Z i x| ≤ C ⟨i,hi⟩ := by simpa using hC ⟨i,hi⟩ x x.property
  exact (he.trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))

/-- The integrated hypotheses used in the speed estimates follow from
the a.e. equations, with a single factor d in the relative error. -/
theorem of_absolute (hab : a ≤ b) (hα : IntervalIntegrable α volume a b)
    (hp : 0 ≤ᵐ[volume.restrict (Icc a b)] α)
    (h : ∀ i < d, AbsolutelyContinuousOnInterval (Z i) a b)
    (hz : ∀ x ∈ Icc a b, Z d x = 0) (hε : 0 ≤ ε)
    (he : ∀ i < d, ∃ R : ℝ → ℝ, IntervalIntegrable R volume a b ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), |deriv (Z i) x - α x * Z (i+1) x| ≤ R x) ∧
      (∫ x in a..b, R x) ≤ ε*(∑ j ∈ Finset.range (i+1), peak a b (Z j))+B) :
    Triangular (clock a b α) (fun i => restrict a b (Z i)) d (ε*d) B := by
  refine ⟨ac_bounded hab h,funext fun x => hz _ x.property,?_⟩
  intro i hi L hL hu
  obtain ⟨R,hr,he,hb⟩ := he i hi
  apply Link.of_ae hα hp (h i hi) hr he
  refine hb.trans ?_
  rw [mul_assoc]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hε
  calc
    _ ≤ ∑ _j ∈ Finset.range (i+1), L := by
      refine Finset.sum_le_sum fun j hj => peak_le hab fun x hx => ?_
      exact hu j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ⟨x,hx⟩
    _ = ((i+1:ℕ):ℝ) * L := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hL

end IntervalChain
end STLC3
