/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreTuple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
variable {f g : ℝ → ℝ} {d e : ℕ} {j k : ℚ} {a b c : ℝ}

open RayHeight
variable {p : ℤ} {N : ℕ} {V : ℝ × ℝ → ℝ}

lemma Laurent.narrow (h : Laurent f d p) (hn : (p:ℝ)/d < N) :
    Tendsto (fun r => r^N/f r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨x,hx,he⟩ := h.scaled
  have ht := (power_zero (sub_pos.mpr hn)).div he hx
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,h.nonzero] with r hr hr'
  change 0 < r at hr
  rw [Pi.div_apply,Real.rpow_sub hr,Real.rpow_natCast]
  have h' := (Real.rpow_pos_of_pos hr ((p:ℝ)/d)).ne'
  field_simp

lemma positive_laurent {M : ℝ × ℝ → ℝ} (hm : (field one).known M)
    (h : ∀ᶠ x in corner, 0 < M x) :
    ∃ d k, ∀ᶠ x in 𝓝[>] (0:ℝ), Laurent (fun r => M (x,r)) d k := by
  rcases ramified hm with he|⟨d,k,hr⟩
  · let := proper one
    obtain ⟨x,hx,hx'⟩ := (h.and he).exists
    exact (hx.ne' hx').elim
  exact ⟨d,k,hr.laurent⟩

/-- Analytic after ramification, with one leading coefficient on every
bounded vertical interval. Only the interval [-2,2] is needed below. -/
def BandSeries (V : ℝ × ℝ → ℝ) (j : ℚ) :=
  ∃ (d : ℕ) (k : ℤ) (U : ℝ × ℝ → ℝ) (c : ℝ), 0 < d ∧ j = (k:ℚ)/d ∧ c ≠ 0 ∧
    (∀ w, AnalyticAt ℝ U (0,w) ∧ U (0,w) = c) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w, |w| ≤ 2 → V (s^d,w) = s^k * U (s,w)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma series_window {u : ℝ → E × ℝ} {b : E × ℝ} {U : E × ℝ → ℝ}
    (hu : one.Tuple u) (ht : Tendsto u (𝓝[>] 0) (𝓝 b))
    (hg : one.known g) (hg' : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hU : AnalyticAt ℝ U b) (hU' : U b ≠ 0)
    (hf : Laurent f d p)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w, |w| ≤ 2 →
      V (r,w) = f r * U ((u r).1, (u r).2 + g r * w)) :
    BandSeries V ((p:ℚ)/d) := by
  obtain ⟨m,hm,q,hq,hq',hq''⟩ := tuple_reparam (hu.prod (one.tuple_scalar hg))
    (ht.prodMk_nhds hg')
  have hd := hf.1
  obtain ⟨_,a,ha,ha',ha''⟩ := hf.reindex hm
  let F := fun x : ℝ × ℝ => q (x.1^d)
  let G := fun x : ℝ × ℝ => ((F x).1.1, (F x).1.2 + (F x).2*x.2)
  let W := fun x : ℝ × ℝ => a x.1 * U (G x)
  have hG (w : ℝ) : G (0,w) = b := by simp [G,F,zero_pow hd.ne',hq']
  refine ⟨d*m,(m:ℤ)*p,W,a 0*U b,Nat.mul_pos hd hm,?_,mul_ne_zero ha' hU',?_,?_⟩
  · rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (m:ℚ),
      mul_div_mul_right _ _ (by positivity : (m:ℚ) ≠ 0)]
  · intro w
    have hw : AnalyticAt ℝ F (0,w) :=
      hq.comp_of_eq ((analytic_fst _).fun_pow _) (zero_pow hd.ne')
    have h₁ := (analytic_fst _).comp hw
    have h₂ := (analytic_snd _).comp hw
    have hv : AnalyticAt ℝ G (0,w) := ((analytic_fst _).comp h₁).prod
      (((analytic_snd _).comp h₁).fun_add (h₂.fun_mul (analytic_snd _)))
    exact ⟨(ha.comp_of_eq (analytic_fst (0,w)) rfl).fun_mul (hU.comp_of_eq hv (hG w)),by simp [W,hG]⟩
  filter_upwards [(powers (Nat.mul_pos hd hm)).eventually he,ha'',
    (powers hd).eventually hq''] with s he ha hq w hw
  have hh : (u (s^(d*m)),g (s^(d*m))) = F (s,w) := by
    rw [pow_mul]
    exact hq
  dsimp only [W,G]
  rw [he w hw,ha,← hh,mul_assoc]


theorem BandSeries.leading (h : BandSeries V j) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ w, |w| ≤ 2 → |V (r,w)/r^(j:ℝ) - c| < ε := by
  obtain ⟨d,k,U,c,hd,rfl,hc,hU,he⟩ := h
  refine ⟨c,hc,?_⟩
  intro ε hε
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ∀ w ∈ Icc (-2:ℝ) 2, |U (s,w)-c| < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w _
    have h := (hU w).1.continuousAt.tendsto
    rw [(hU w).2] at h
    exact (h.eventually (ball_mem_nhds c hε)).mono fun z hz => by
      rwa [Real.dist_eq] at hz
  apply small_powers hd
  filter_upwards [he,hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s he hh hs w hw
  change 0 < s at hs
  rw [he w hw,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,← Real.rpow_natCast_mul hs.le,
    mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),Real.rpow_intCast,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ hs.ne')]
  exact hh _ (abs_le.mp hw)

theorem BandSeries.floor (h : BandSeries V j) (hj : (j:ℝ) < N) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w, |w| ≤ 2 → r^N < |V (r,w)| := by
  obtain ⟨c,hc,he⟩ := h.leading
  have hc' := half_pos (abs_pos.mpr hc)
  filter_upwards [he _ hc',power_lt hj (|c|/2)⁻¹,self_mem_nhdsWithin] with r he hh hr w hw
  change 0 < r at hr
  rw [Real.rpow_natCast,inv_mul_lt_iff₀ hc'] at hh
  apply hh.trans
  rw [← lt_div_iff₀ (Real.rpow_pos_of_pos hr _),← abs_of_pos (Real.rpow_pos_of_pos hr (j:ℝ)),
    ← abs_div]
  have h₁ := abs_sub_le c (V (r,w)/r^(j:ℝ)) 0
  rw [sub_zero,sub_zero] at h₁
  rw [abs_sub_comm] at h₁
  linarith only [he w hw,h₁]

end Tame.Radius
end STLC3
