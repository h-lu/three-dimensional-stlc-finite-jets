/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionFollow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Average Tame Tame.Radius RayHeight
variable {ι : Type} [Fintype ι] {m : ℕ} {v : ι → Input m}
  {a : Coeff ι} {w : Signal m} {X : System m}
  {f : ℝ → State} {p : PathSpace} {d : ℕ} {s r t C K : ℝ}

variable {c : ι → ℝ → ℝ}

lemma rescale (hr : 0 < r) (hC : 0 < C) (hK : 0 < K)
    (hf : ContinuousOn f (Icc 0 r)) (hz : f 0 = 0)
    (hb : ∀ s ∈ Icc 0 r, ‖f s‖ ≤ K)
    (hc : ∀ i, ContinuousOn (c i) (Icc 0 r))
    (hn : ∀ i s, s ∈ Icc 0 r → c i s ∈ Icc 0 C)
    (hd : ∀ s ∈ Ioo 0 r, HasDerivAt f (∑ i, c i s • X.velocity (v i) (f s)) s) :
    ∃ (a : Coeff ι) (p : PathSpace), ‖a‖ ≤ C*r ∧ ‖p‖ ≤ K ∧ Nonnegative a ∧
      extPath p 0 = 0 ∧ p finish = f r ∧
      ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (extPath p) (rhs v X a p s) s := by
  let τ := fun u : UnitTime => r*u.val
  have hτ : Continuous τ := continuous_const.mul continuous_subtype_val
  have hτ' (u : UnitTime) : τ u ∈ Icc 0 r :=
    ⟨mul_nonneg hr.le u.property.1,mul_le_of_le_one_right hr.le u.property.2⟩
  let p : PathSpace := ⟨_,hf.comp_continuous hτ hτ'⟩
  let a : Coeff ι := fun i => ⟨fun u => r*c i (τ u),
    continuous_const.mul ((hc i).comp_continuous hτ hτ')⟩
  have he (u : ℝ) (hu : u ∈ UnitTime) : extPath p u = f (r*u) := by
    rw [extPath,projIcc_of_mem _ hu]; rfl
  refine ⟨a,p,?_,(p.norm_le hK.le).mpr (fun u => hb _ (hτ' u)),
    fun i u => mul_nonneg hr.le (hn i _ (hτ' u)).1,?_,?_,?_⟩
  · rw [mul_comm,pi_norm_le_iff_of_nonneg (mul_pos hr hC).le]
    intro i
    rw [(a i).norm_le (mul_pos hr hC).le]
    intro u
    change ‖r*c i (τ u)‖ ≤ _
    have h := hn i _ (hτ' u)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le h.1)]
    exact mul_le_mul_of_nonneg_left h.2 hr.le
  · rw [he _ (left_mem_Icc.mpr zero_le_one),mul_zero,hz]
  · change f (r*1) = _
    rw [mul_one]
  intro s hs
  have hm : r*s ∈ Ioo 0 r := ⟨mul_pos hr hs.1,mul_lt_of_lt_one_right hr hs.2⟩
  have ht : HasDerivAt (fun u => r*u) r s := by
    simpa using (hasDerivAt_id' s).const_mul r
  have hder := (hd _ hm).scomp_of_eq s ht rfl
  have hv : rhs v X a p s = r • (∑ i, c i (r*s) • X.velocity (v i) (f (r*s))) := by
    rw [rhs,he s (Ioo_subset_Icc_self hs),Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [atTime,projIcc_of_mem _ (Ioo_subset_Icc_self hs),smul_smul]
    rfl
  rw [hv]
  exact hder.congr_of_eventuallyEq ((eventually_mem_set.mpr
    (isOpen_Ioo.mem_nhds hs)).mono fun _ h => he _ (Ioo_subset_Icc_self h))


lemma short_icc {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝 (0:ℝ), P s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc 0 r, P s := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp hp
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr s hs
  exact he s (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
                 exact hs.2.trans_lt hr.2)

lemma short_ioc {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), P s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Ioc 0 r, P s := by
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr s hs
  exact he ⟨hs.1,hs.2.trans_lt hr.2⟩

theorem analytic_follow (hv : ∀ i, InCube (v i)) (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hc : ∀ i, AnalyticAt ℝ (c i) 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ i, 0 ≤ c i s) ∧
      HasDerivAt f (∑ i, c i s • X.velocity (v i) (f s)) s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), f s ∈ X.reachable (C*s) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp (follow hv X)
  obtain ⟨b,hb⟩ := Finite.bddAbove_range fun i => c i 0
  let C := |b|+1
  have hC : 0 < C := by unfold C; positivity
  have h₁ := hf.continuousAt.norm.eventually_le_const
    (show ‖f 0‖ < δ/2 by rw [hz,norm_zero]; exact half_pos hδ)
  have h₂ (i) : ∀ᶠ s in 𝓝 (0:ℝ), c i s ≤ C :=
    (hc i).continuousAt.eventually_le_const
      (show c i 0 < C from (hb (mem_range_self i)).trans_lt
        ((le_abs_self b).trans_lt (lt_add_one _)))
  have h₃ (i) : 0 ≤ c i 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hc i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (he.mono fun _ h => h.1 i)
  refine ⟨Fintype.card ι*C + 1,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hC),short_ioc he,short_icc h₁,
    short_icc hf.eventually_analyticAt,short_icc (eventually_all.mpr h₂),
    short_icc (eventually_all.mpr fun i => (hc i).eventually_analyticAt)]
      with r hr he hb hf h₂ hc
  obtain ⟨a,p,ha,hp,hn,h₀,hp',hd⟩ := rescale (X := X) (v := v) (c := c) hr.1 hC
    (half_pos hδ) (fun s h => (hf s h).continuousAt.continuousWithinAt) hz hb
    (fun i s h => (hc s h i).continuousAt.continuousWithinAt)
    (fun i s h => ⟨h.1.eq_or_lt.elim (fun hs => hs ▸ h₃ i)
      (fun hs => (he s ⟨hs,h.2⟩).1 i),h₂ s h i⟩)
    (fun s h => (he s ⟨h.1,h.2.le⟩).2)
  have hm : (a,p) ∈ ball (0:Coeff ι × PathSpace) δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (ha.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hr.2))
      (hp.trans_lt (half_lt_self hδ))
  rw [← hp']
  apply X.reachable_mono _ (hh (a,p) hm hn h₀ hd)
  rw [budget,add_mul,one_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right hr.1.le)

end Motion
end STLC3
