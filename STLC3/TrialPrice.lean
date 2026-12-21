/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialReset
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


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

lemma price_coefficient (f : Family B D F i X univ K) (j : Fin n) {d : ℕ}
    (ht : f.slotCharge j*grain^d ≲ₐ grain^L) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧
      (∀ᶠ s in tiny, f.toll s j*s^d = s^L*r s) ∧
      AtScale (f.slotCharge j*grain^d) (grain^L) (r 0) := by
  have ha := (component f.toll_analytic j).fun_mul
    ((analyticAt_id (𝕜 := ℝ) (z := (0:ℝ))).fun_pow d)
  obtain ⟨r,hr,he⟩ := Spot.coefficient ha ht
  exact ⟨r,hr,tiny_limit.eventually he,AtScale.from_limit
    (hr.continuousAt.tendsto.comp tiny_limit) (along_eq.mpr (tiny_limit.eventually he))⟩

lemma Retime.create {e : Trial → ℝ} {d : ℕ} (hd : 0 < d)
    (ht : f.slotCharge j*grain^d ≪ₐ grain^L)
    (ha : AnalyticAt ℝ e 0) (hz : ∀ᶠ s in tiny, e (s,0) = 0)
    (hm : ∀ᶠ p in trials, X.evolve (corner_cube (i j))
      (f.dur p.1 j + p.1^d*e p) (u₀ p) = u₁ p) :
    Nonempty (f.Retime j L u₀ u₁) := by
  obtain ⟨r,hr,he,hv⟩ := f.price_coefficient j ht.weak
  have hr₀ := hv.unique (AtScale.zero ht) (pow_ne_zero _ grain_pos.ne')
  refine ⟨⟨fun p => f.dur p.1 j+p.1^d*e p,fun p => r p.1*e p,
    ((component f.dur_analytic j).comp_of_eq (analytic_fst _) rfl).fun_add
      (((analytic_fst _).fun_pow _).fun_mul ha),?_,?_,
    (hr.comp_of_eq (analytic_fst _) rfl).fun_mul ha,?_,?_,hm⟩⟩
  · simp [f.dur_zero,zero_pow hd.ne']
  · filter_upwards [hz] with s hs
    rw [hs,mul_zero,add_zero]
  · exact Eventually.of_forall fun k => by rw [hr₀,zero_mul]
  filter_upwards [tendsto_fst.eventually he] with p hp
  rw [mul_add,← mul_assoc _ _ (e p),hp,mul_assoc]

lemma Retime.fixed_duration
    (hm : ∀ᶠ p in trials, X.evolve (corner_cube (i j)) (f.dur p.1 j) (u₀ p) = u₁ p) :
    Nonempty (f.Retime j L u₀ u₁) := by
  refine ⟨⟨fun p => f.dur p.1 j,0,(component f.dur_analytic j).comp_of_eq (analytic_fst _) rfl,
    by simp [f.dur_zero],Eventually.of_forall fun _ => rfl,analyticAt_const,
    Eventually.of_forall fun _ => rfl,?_,hm⟩⟩
  exact Eventually.of_forall fun _ => by simp

end Hierarchy.Family

end STLC3
