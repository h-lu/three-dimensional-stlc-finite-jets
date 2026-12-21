/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SliceDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {ι : Type*} [Fintype ι] {p : E} {f : E × H → ℝ} {r : ℝ}

def OnBall (f : E × H → ℝ) (x : E) (r k M : ℝ) :=
  ∀ h : H, ‖h‖ < r → |k * f (x,h)| ≤ M

omit [NormedSpace ℝ E] [NormedSpace ℝ H] in
lemma Observed.estimate {a : E → ℝ} (h : Observed f p a) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ k M : ℝ, OnBall f x r k M → |k*a x| ≤ C*M := by
  obtain ⟨C,hC,he⟩ := h r hr
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with x hx k M hM
  obtain ⟨t,ht,hh⟩ := hx
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [mul_left_comm,← abs_mul]
  exact mul_le_mul_of_nonneg_left (hM t ht) hC.le

lemma slice_sum {x : E} {h : H} {a : ι → ℝ} {b : ι → E × H → ℝ} (n : ℕ)
    (hb : ∀ i, AnalyticAt ℝ (b i) (x,h)) {k : ℝ}
    (he : ∀ᶠ v in 𝓝 h, f (x,v) = ∑ i, a i * b i (x,v)) :
    ‖iteratedFDeriv ℝ n (fun y => k*f (x,y)) h‖ ≤
      ∑ i, |k*a i| * ‖iteratedFDeriv ℝ n (b i) (x,h)‖ := by
  let F := fun (i : ι) (y : H) => b i (x,y)
  have hc (i : ι) : ContDiffAt ℝ n (F i) h :=
    ((hb i).comp (x := h) (f := fun y => (x,y)) (analyticAt_const.prod analyticAt_id)).contDiffAt
  have ha : (fun y => k*f (x,y)) =ᶠ[𝓝 h] fun y => ∑ i, (k*a i) • F i y := by
    filter_upwards [he] with v hv
    simp only [hv,Finset.mul_sum,F,smul_eq_mul,mul_assoc]
  rw [(ha.iteratedFDeriv ℝ n).self_of_nhds,iteratedFDeriv_fun_sum_apply
    (f := fun i y => (k*a i) • F i y) (fun i _ => (hc i).const_smul _)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [iteratedFDeriv_const_smul_apply' (hc i),norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (slice_le (hb i) n) (abs_nonneg _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

theorem derivative_bound (hf : AnalyticAt ℝ f (p,0)) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ ball p δ, ∀ k M : ℝ, OnBall f x r k M → ∀ h : H, ‖h‖ < δ →
        ‖iteratedFDeriv ℝ n (fun y => k*f (x,y)) h‖ ≤ C*M := by
  obtain ⟨ι,ht,a,b,_,hb,ho,he⟩ := normalize hf
  choose B hB h₁ using fun i => (ho i).estimate hr
  obtain ⟨δ,hδ,h₂⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((eventually_all.mpr (fun i => (hb i).eventually_analyticAt)).and
      ((eventually_eventually_nhds.mpr he).and
        (continuousAt_fst.tendsto.eventually (eventually_all.mpr h₁))))
  let U := closedBall (p,(0:H)) δ
  have ha (i : ι) (z) (hz : z ∈ U) := (h₂ hz).1 i
  refine ⟨δ,hδ,?_⟩
  intro n
  choose D hD using fun i => (isCompact_closedBall (p,(0:H)) δ).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ n (b i)) (fun z hz =>
      ((ha i z hz).contDiffAt.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt)
  refine ⟨(∑ i, B i * |D i|)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => mul_nonneg (hB i).le (abs_nonneg _)) one_pos,?_⟩
  intro x hx k M hM h hh
  have hz : (x,h) ∈ U := by
    unfold U
    rw [mem_closedBall,Prod.dist_eq,dist_zero_right]
    exact max_le (mem_ball.mp hx).le hh.le
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simpa using hr))
  have ht : Tendsto (fun v : H => (x,v)) (𝓝 h) (𝓝 (x,h)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hu := (h₂ hz).2.2
  apply (slice_sum (a := fun i => a i x) n (fun i => ha i _ hz)
    (ht.eventually (h₂ hz).2.1)).trans
  rw [add_mul,one_mul,Finset.sum_mul]
  apply le_add_of_le_of_nonneg _ hm
  apply Finset.sum_le_sum
  intro i _
  have hw := (hD i _ hz).trans (le_abs_self _)
  rw [mul_right_comm]
  exact mul_le_mul (hu i k M hM) hw (norm_nonneg _) (mul_nonneg (hB i).le hm)

end AnalyticGerm
end STLC3
