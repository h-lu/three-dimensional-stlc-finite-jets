/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteOrder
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

variable {d : ℕ} {p : E} {b : Fin d → E × ℝ → ℝ}

lemma jet_analytic {r : ℝ} (hb : ∀ i, AnalyticAt ℝ (b i) (p,r)) (c : Fin d → ℝ) :
    AnalyticAt ℝ (fun z : (E × (Fin d → ℝ)) × ℝ => jetValue b z.1.1 z.1.2 z.2)
      ((p,c),r) := by
  apply Finset.analyticAt_fun_sum (f := fun (i : Fin d) (z : (E × (Fin d → ℝ)) × ℝ) =>
    z.1.2 i * (z.2^i.val + z.2^d * b i (z.1.1,z.2)))
  intro i _
  let hi := (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)
  exact ((hi.analyticAt _).comp ((analytic_snd _).comp (analytic_fst _))).fun_mul
    (((analytic_snd _).fun_pow i.val).fun_add
      (((analytic_snd _).fun_pow d).fun_mul
        ((hb i).comp_of_eq (x := ((p,c),r)) (((analytic_fst _).comp (analytic_fst _)).prod (analytic_snd _)) rfl)))

lemma normalized_bound (hb : ∀ i, AnalyticAt ℝ (b i) (p,0)) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in 𝓝 p, ∀ c : Fin d → ℝ, ‖c‖ = 1 →
      ∃ t : ℝ, |t| < r ∧ ε < |jetValue b x c t| := by
  have h : ∀ᶠ z : E × ℝ in 𝓝 (p,0), ∀ c ∈ sphere (0:Fin d → ℝ) 1,
      ∃ t : ℝ, |t| < r ∧ z.2 < |jetValue b z.1 c t| := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro c hc
    have hn : c ≠ 0 := fun hh => by simp [hh] at hc
    have ht : Tendsto (fun t : ℝ => (p,t)) (𝓝 0) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have ha : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, AnalyticAt ℝ (b i) (p,t) :=
      ht.eventually (eventually_all.mpr fun i => (hb i).eventually_analyticAt)
    have he : ∃ᶠ t in 𝓝 (0:ℝ), jetValue b p c t ≠ 0 := by
      intro hh
      exact jet_regular hb hn (hh.mono fun _ h => not_not.mp h)
    obtain ⟨t,hne,h₁,h₂⟩ := (he.and_eventually (ha.and
      (continuousAt_id.abs.eventually (gt_mem_nhds (by simpa using hr))))).exists
    have hJ : ContinuousAt (fun z : (E × ℝ) × (Fin d → ℝ) => |jetValue b z.1.1 z.2 t|) ((p,0),c) := by
      let h' := fun z : (E × ℝ) × (Fin d → ℝ) => ((z.1.1,z.2),t)
      have h'c : ContinuousAt h' ((p,0),c) := by unfold h'; fun_prop
      exact ((jet_analytic h₁ c).continuousAt.comp (f := h') (x := ((p,(0:ℝ)),c)) h'c).abs
    filter_upwards [continuousAt_fst.snd.eventually_lt hJ (abs_pos.mpr hne)] with z hz
    exact ⟨t,h₂,hz⟩
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [ball_mem_nhds p hδ] with x hx c hc
  apply hδ' (x,δ/2) _ c (mem_sphere_zero_iff_norm.mpr hc)
  rw [mem_ball,Prod.dist_eq,dist_zero_right,Real.norm_of_nonneg (half_pos hδ).le]
  exact max_lt hx (half_lt_self hδ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma jet_smul (b : Fin d → E × ℝ → ℝ) (p : E) (c : Fin d → ℝ) (k t : ℝ) :
    jetValue b p (k • c) t = k * jetValue b p c t := by
  simp only [jetValue,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]


lemma jet_estimate (hb : ∀ i, AnalyticAt ℝ (b i) (p,0)) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ c : Fin d → ℝ,
      ∃ t : ℝ, |t| < r ∧ ‖c‖ ≤ C * |jetValue b x c t| := by
  obtain ⟨ε,hε,he⟩ := normalized_bound hb hr
  refine ⟨ε⁻¹,inv_pos.mpr hε,?_⟩
  filter_upwards [he] with x hx c
  by_cases hc : c = 0
  · exact ⟨0,by simpa using hr,by simp [hc,jetValue]⟩
  have hn := norm_pos_iff.mpr hc
  have h₀ : ‖‖c‖⁻¹ • c‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  obtain ⟨t,ht,hb'⟩ := hx _ h₀
  rw [jet_smul,abs_mul,abs_of_pos (inv_pos.mpr hn),lt_inv_mul_iff₀ hn,mul_comm] at hb'
  exact ⟨_,ht,(le_inv_mul_iff₀ hε).mpr hb'.le⟩

theorem uniform_truncation [FiniteDimensional ℝ E] {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f (p,0)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (a : E → Fin d → ℝ) (b : Fin d → E × ℝ → ℝ),
      AnalyticAt ℝ a p ∧ (∀ i, AnalyticAt ℝ (b i) (p,0)) ∧
      (∀ᶠ z in 𝓝 (p,(0:ℝ)), f z = jetValue b z.1 (a z.1) z.2) ∧
      ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p,
        ∃ t : ℝ, |t| < r ∧ ‖a x‖ ≤ C * |f (x,t)| := by
  obtain ⟨d,hd,a,b,ha,hb,he⟩ := truncate hf
  refine ⟨d,hd,_,b,AnalyticAt.pi ha,hb,he,?_⟩
  obtain ⟨s,hs,h₁⟩ := Metric.eventually_nhds_iff_ball.mp he
  intro r hr
  obtain ⟨C,hC,h₂⟩ := jet_estimate hb (lt_min hr hs)
  refine ⟨C,hC,?_⟩
  filter_upwards [h₂,ball_mem_nhds p hs] with x hx hx'
  obtain ⟨t,ht,hh⟩ := hx (fun i => a i x)
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  have h₃ := h₁ (x,t) (by
    rw [mem_ball,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs]
    exact max_lt hx' ht₂)
  refine ⟨t,ht₁,?_⟩
  rw [h₃]
  exact hh

end AnalyticGerm
end STLC3
