/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Slab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame
variable {m : ℕ} {X : System m} {F : Frame}

namespace Correction
variable (D : F.Correction X)

lemma height :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in 𝓝 (0 : Params), |F.Z (D.V p) - F.Z p.1.2| ≤ B*|p.1.1| := by
  obtain ⟨b,S,hS,hl⟩ := ((F.Z.analyticAt _).comp D.analytic).contDiffAt.exists_lipschitzOnWith
  let A := fun p : Params => (((0:ℝ),p.1.2),p.2)
  have ht : Tendsto A (𝓝 0) (𝓝 0) := (show ContinuousAt A 0 by unfold A; fun_prop).tendsto
  have ht' : Tendsto (fun p : Params => (p.1.2,p.2)) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun p : Params => (p.1.2,p.2)) 0 by fun_prop).tendsto
  refine ⟨b+1,by positivity,?_⟩
  filter_upwards [hS,ht.eventually hS,ht'.eventually D.center] with p hp hp' hc
  change F.Z (D.V (A p)) = F.Z p.1.2 at hc
  have he := hl.dist_le_mul _ hp _ hp'
  simp only [Function.comp_apply,hc,Real.dist_eq] at he
  have hd : dist p (A p) = |p.1.1| := by
    simp [A,Prod.dist_eq,abs_nonneg]
  rw [hd] at he
  linarith [abs_nonneg p.1.1]

lemma normalized :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ p in 𝓝 (0 : Params), 0 < p.1.1 →
      ∃ b, X.ByWord D.w.length (C*p.1.1) (p.1.1^D.k • p.1.2) b ∧
        F.P b = p.1.1^D.k • p.2 ∧
        |F.Z b - F.Z (p.1.1^D.k • p.1.2)| ≤ B*p.1.1^D.k*p.1.1 := by
  obtain ⟨B,hB,hb⟩ := D.height
  obtain ⟨C,hC,hc⟩ := D.family.cost
  obtain ⟨δ,hδ,he⟩ := X.byWord_small
  have ht : Tendsto (fun p : Params => (p.1.1,D.y p)) (𝓝 0) (𝓝 0) := by
    have hh := D.ana.continuousAt.tendsto
    rw [D.zero] at hh
    exact (continuousAt_fst.fst.tendsto).prodMk_nhds hh
  have hs : ∀ᶠ p in 𝓝 (0 : Params), ‖p.1.1^D.k • p.1.2‖ + C*p.1.1 ≤ δ :=
    (show ContinuousAt (fun p : Params => ‖p.1.1^D.k • p.1.2‖ + C*p.1.1) 0 by
      fun_prop).tendsto.eventually_le_const (by simpa)
  refine ⟨C,B,hC,hB,?_⟩
  filter_upwards [hb,ht.eventually hc,hs,D.hit,D.realize] with p hp hc' hs' hx hr hpos
  obtain ⟨hn,hl⟩ := hc' hpos
  have hw := he hn hl hs'
  rw [hr] at hw
  refine ⟨_,hw,by rw [map_smul,hx],?_⟩
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (pow_pos hpos _)]
  rw [abs_of_pos hpos] at hp
  exact (mul_le_mul_of_nonneg_left hp (pow_pos hpos _).le).trans_eq (by ring)

end Correction

/-- Proposition 2.3(1). Fix k and the word length before choosing the size
of the normalized source and target balls. -/
theorem Horizontal.move (h : F.Horizontal X) :
    ∃ k N : ℕ, 0 < k ∧ ∀ A : ℝ, 0 < A →
      ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
        ∀ q : State, ‖q‖ ≤ A*d → ∀ x : Plane, ‖x‖ ≤ A*d →
          ∃ b, X.ByWord N (C*d^(k:ℝ)⁻¹) q b ∧ F.P b = x ∧
            |F.Z b - F.Z q| ≤ B*d*d^(k:ℝ)⁻¹ := by
  obtain ⟨D⟩ := h.correction
  obtain ⟨C,B,hC,hB,he⟩ := D.normalized
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨D.k,D.w.length,D.pos,?_⟩
  intro A hA
  let M := A/r+1
  have hM : 0 < M := by unfold M; positivity
  have hAM : A < M*r := by unfold M; rw [add_mul,div_mul_cancel₀ _ hr.ne']; linarith
  let t := (D.k:ℝ)⁻¹
  let s := fun d : ℝ => (M*d)^t
  have ht : Tendsto (fun d => M*d) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (fun d => M*d) 0 by fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact mul_pos hM hd
  have hroot : Tendsto s (𝓝[>] 0) (𝓝[>] 0) := (tendsto_root D.pos).comp ht
  refine ⟨C*M^t,B*M*M^t,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hroot.eventually (Ioo_mem_nhdsGT hr)]
    with d hd hs q hq x hx
  change 0 < d at hd
  have hp := mul_pos hM hd
  have hs' : s d ^ D.k = M*d := Real.rpow_inv_natCast_pow hp.le D.pos.ne'
  let p : Params := ((s d,(M*d)⁻¹ • q),(M*d)⁻¹ • x)
  have hb : p ∈ ball (0:Params) r := by
    have hle : A*d < M*d*r := (mul_lt_mul_of_pos_right hAM hd).trans_eq (by ring)
    simp only [mem_ball,dist_zero_right,p,Prod.norm_def,max_lt_iff,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_lt_iff₀ hp]
    exact ⟨⟨by rw [Real.norm_of_nonneg hs.1.le]; exact hs.2, hq.trans_lt hle⟩,hx.trans_lt hle⟩
  obtain ⟨b,hw,hb',hz⟩ := hr' p hb hs.1
  have hs'' : s d = M^t*d^t := Real.mul_rpow hM.le hd.le
  simp only [p,hs',smul_inv_smul₀ hp.ne'] at hw hb' hz
  rw [hs''] at hw hz
  refine ⟨b,by rw [mul_assoc]; exact hw,hb',hz.trans_eq ?_⟩
  unfold t
  ring

end Frame
end STLC3
