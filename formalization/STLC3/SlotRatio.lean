/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

variable {f j}
/-- A separate auxiliary coordinate tends to zero with the two strip
coordinates. Consequently the lower bound may depend on the chosen
arc before selection, and a single positive constant works afterwards. -/
theorem ratio_uniform {p r : ℝ × ℝ → ℝ}
    (hp : AnalyticAt ℝ p 0) (hr : AnalyticAt ℝ r 0)
    (hn : ∀ z, 0 ≤ p z)
    (h : ∀ a : f.Pick j, ∃ d : ℝ, 0 < d ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), d * p (a.path s) ≤ r (a.path s)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ u ∈ Icc 0 (f.dur s j), d * p (s,u) ≤ r (s,u) := by
  let bad := fun z : (ℝ × ℝ) × ℝ =>
    f.window j z.1 ∧ 0 < z.2 ∧ r z.1 < z.2 * p z.1
  have hb : FiniteTest bad := by
    have ha := analytic_fst (0:(ℝ × ℝ) × ℝ)
    have ht : FiniteTest (fun z : (ℝ × ℝ) × ℝ => f.window j z.1) := by
      have hf := (analytic_fst _).comp ha
      have hs := (analytic_snd _).comp ha
      exact (FiniteTest.lt analyticAt_const hf).and
        ((FiniteTest.le analyticAt_const hs).and
          (FiniteTest.le hs ((component f.dur_analytic j).comp_of_eq hf rfl)))
    exact ht.and ((FiniteTest.lt analyticAt_const (analytic_snd _)).and
      (FiniteTest.lt (hr.comp_of_eq ha rfl) ((analytic_snd _).fun_mul (hp.comp_of_eq ha rfl))))
  by_cases he : ∃ᶠ z in 𝓝 0, bad z
  · obtain ⟨g,hg,hz,hh⟩ := hb.arc he
    let a : f.Pick j := ⟨_,(analytic_fst _).comp hg,congrArg Prod.fst hz,hh.mono fun _ hs => hs.1⟩
    obtain ⟨d,hd,hl⟩ := h a
    have ht : Tendsto (fun s => (g s).2) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
      simpa only [Function.comp_apply,hz,Prod.snd_zero] using!
        ((analytic_snd _).comp hg).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨s,hs,hs',hs''⟩ := (hh.and (hl.and (ht.eventually_le_const hd))).exists
    exact (hs.2.2.not_ge ((mul_le_mul_of_nonneg_right hs'' (hn _)).trans hs')).elim
  rw [not_frequently] at he
  obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d/2,half_pos hd,shrink f j (p := fun z => d/2 * p z ≤ r z) ?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ × ℝ) hd] with z hz hw
  have ht : (z,d/2) ∈ ball (0 : (ℝ × ℝ) × ℝ) d := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨hz,?_⟩
    simpa only [Prod.snd_zero,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
      using half_lt_self hd
  exact le_of_not_gt fun h' => hh ht ⟨hw,half_pos hd,h'⟩

theorem norm_ratio {p : ℝ × ℝ → Plane} {l r : ℝ × ℝ → ℝ}
    (hp : AnalyticAt ℝ p 0) (hl : AnalyticAt ℝ l 0) (hr : AnalyticAt ℝ r 0)
    (h : ∀ a : f.Pick j, ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ‖p (a.path s)‖ * |l (a.path s)| ≤ C * |r (a.path s)|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ u ∈ Icc 0 (f.dur s j), ‖p (s,u)‖ * |l (s,u)| ≤ C * |r (s,u)| := by
  have he : ∀ a : f.Pick j, ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      d * (‖p (a.path s)‖^2 * l (a.path s)^2) ≤ r (a.path s)^2 := by
    intro a
    obtain ⟨C,hC,ha⟩ := h a
    refine ⟨(C^2)⁻¹,by positivity,?_⟩
    filter_upwards [ha] with s hs
    have hh := (sq_le_sq₀ (by positivity) (by positivity)).mpr hs
    rwa [mul_pow,mul_pow,sq_abs,sq_abs,← inv_mul_le_iff₀ (by positivity : 0 < C^2)] at hh
  obtain ⟨d,hd,hh⟩ := ratio_uniform ((analytic_sqnorm hp).fun_mul (hl.fun_pow 2))
    (hr.fun_pow 2) (fun _ => by positivity) he
  refine ⟨(Real.sqrt d)⁻¹,by positivity,?_⟩
  filter_upwards [hh] with s hs u hu
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_abs,sq_abs,inv_pow,Real.sq_sqrt hd.le,le_inv_mul_iff₀ hd]
  exact hs u hu

end Hierarchy.Family
end STLC3
