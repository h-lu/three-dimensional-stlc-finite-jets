/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionReplay
public import STLC3.MassRemoval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion.Remove
variable {ι : Type*} [Fintype ι] {n : ℕ} {v : ι → Input n}
    {X : System n} {h : Coeff ι} {x y e : State}
    {q a : ℝ → State} {t m η ε r : ℝ} {k : ℝ → ℝ}


def drive (X : System n) (v : ι → Input n) (h : Coeff ι) (t : ℝ) (x : State) :=
  ∑ i, atTime h i t • X.velocity (v i) x

lemma lip (hv : ∀ i, InCube (v i)) (h : Coeff ι) (t : ℝ)
    (hx : ‖x‖ ≤ X.region.r) (hy : ‖y‖ ≤ X.region.r) :
    ‖drive X v h t x-drive X v h t y‖ ≤ budget h * X.region.K * ‖x-y‖ := by
  rw [drive,drive,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, ‖h‖ * (X.region.K * ‖x-y‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← smul_sub,norm_smul]
      exact mul_le_mul (((h i).norm_coe_le_norm _).trans (norm_le_pi_norm h i))
        (X.region.lip (hv i) hx hy) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [budget,mul_assoc]

/-- A tolerance on the vertical error fixes one common neighbourhood
for all coefficient functions and comparison curves. -/
theorem motion (hv : ∀ i, InCube (v i)) (X : System n) (e : State) (hε : 0 < ε) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ {h : Coeff ι} {q a : ℝ → State} {k : ℝ → ℝ} {m : ℝ},
    ‖h‖ < r → (∀ t ∈ UnitTime, ‖q t‖ < r) →
    ContinuousOn k UnitTime → (∀ t ∈ UnitTime, 0 ≤ k t ∧ m ≤ k t) →
    (∀ t ∈ UnitTime, HasDerivWithinAt q (a t) UnitTime t) →
    (∀ t ∈ UnitTime, ‖a t-drive X v h t (q t)-k t • e‖ ≤ η*k t) →
    ∃ d : ℝ, 0 ≤ d ∧ m ≤ d ∧ ‖q 1-endpoint hv X (h,q 0)-d • e‖ ≤ ε*d := by
  let δ := fun z : Coeff ι × State => budget z.1 * X.region.K
  have ht : Tendsto δ (𝓝 0) (𝓝 0) := by
    have hc : Continuous δ := by unfold δ budget; fun_prop
    simpa [δ,budget] using hc.tendsto 0
  have he : ∀ᶠ z in 𝓝 (0:Coeff ι × State), δ z * ‖e‖ < ε/4 := by
    have h₁ := ht.mul_const ‖e‖
    rw [zero_mul] at h₁
    exact h₁.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp ((derivative hv X).and
    ((start_eq hv X).and (he.and (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))))))
  refine ⟨min r X.region.r, ε/4, lt_min hr X.region.rpos, by linarith, ?_⟩
  intro h q a k m hh hq hk hm ha hd
  have h₀ : 0 ∈ UnitTime := left_mem_Icc.mpr zero_le_one
  have h₁ : 1 ∈ UnitTime := right_mem_Icc.mpr zero_le_one
  let z := (h,q 0)
  obtain ⟨⟨hb,hp⟩,hz,he',hu⟩ := hs z (by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (lt_min_iff.mp hh).1 (lt_min_iff.mp (hq 0 h₀)).1)
  let p := Average.extPath (path hv X z)
  have hi : q 0 = p 0 := by
    unfold p Average.extPath
    rw [projIcc_of_mem _ h₀]
    exact hz.symm
  have hd₀ : 0 ≤ δ z := mul_nonneg (by unfold budget; positivity) X.region.Kpos.le
  have hb' (t : ℝ) : ‖p t‖ ≤ X.region.r := ((path hv X z).norm_coe_le_norm _).trans hb
  have hc (t : ℝ) (ht : t ∈ UnitTime) :
      ‖a t-rhs v X z.1 (path hv X z) t-k t • e‖ ≤ ε/4*k t + δ z*‖q t-p t‖ := by
    change ‖a t-drive X v h t (p t)-k t • e‖ ≤ _
    rw [show a t-drive X v h t (p t)-k t • e =
      (a t-drive X v h t (q t)-k t • e)+(drive X v h t (q t)-drive X v h t (p t)) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hd _ ht)
      (lip hv h t (lt_min_iff.mp (hq t ht)).2.le (hb' t)))
  obtain ⟨d,h₁d,h₂d,h₃d⟩ := estimate hk (fun u hu => (hm u hu).1)
    (fun u hu => (hm u hu).2) (show 0 ≤ ε/4 by linarith) hd₀ (le_of_lt hu) hi ha hp hc
  have hf : p 1 = endpoint hv X z := by
    unfold p Average.extPath
    rw [projIcc_of_mem _ h₁]
    rfl
  rw [hf] at h₃d
  exact ⟨d,h₁d,h₂d,h₃d.trans (mul_le_mul_of_nonneg_right (by linarith only [he']) h₁d)⟩

end Motion.Remove
end STLC3
