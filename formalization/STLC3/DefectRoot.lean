/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

lemma solved_correction (H : Law A) (hf : FiniteGerm f)
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s ≠ 0) (hd : 0 < d)
    (ha : AnalyticAt ℝ B 0) (hb : B 0 = 0)
    (he : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 →
      correction A f (p.1^d) (y+p.2) = B p) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), radial g s = (d:ℝ)*correction A f (s^d) (y+g s) := by
  obtain ⟨N,C,hC,hN,hl⟩ := H.boost hf hn hd y
  let D := fun p => (d:ℝ)*B p + (N:ℝ)*p.2
  have hD : AnalyticAt ℝ D 0 :=
    (analyticAt_const.fun_mul ha).fun_add (analyticAt_const.fun_mul (analytic_snd _))
  have h₀ : D 0 = 0 := by simp [D,hb]
  obtain ⟨b,hb',hL⟩ := lip_extension hD hl
    (he.mono fun _ hp h => by rw [boosted,hp h])
  obtain ⟨g,hg,hg₀,hg'⟩ := solve_exact hD h₀ hb' hC hN hL
  have ht : Tendsto (fun s => (s,g s)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (by simpa only [hg₀] using hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  refine ⟨g,hg,?_⟩
  filter_upwards [ht.eventually he,hg',self_mem_nhdsWithin] with s hs hh hp
  rw [hs hp]
  exact add_right_cancel hh

lemma correction_original (hd : 0 < d) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), radial g s = (d:ℝ)*correction A f (s^d) (y+g s)) :
    ∃ h, FiniteGerm h ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), radial h t = correction A f t (h t) := by
  let h := fun t => y+g (root d t)
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), h (s^d) = y+g s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [show h (s^d) = y+g (root d (s^d)) from rfl,pow_root hd (le_of_lt hs)]
  have ha := (from_power hd (analyticAt_const.fun_add hg) hh).1
  refine ⟨h,ha,small_powers hd ?_⟩
  filter_upwards [he,hh,chain_euler hd ha.known hh] with s hs hu hv
  rw [radial,smul_eq_mul,hv,deriv_const_add,hu,← smul_eq_mul,← radial,hs,
    mul_div_cancel_left₀ _ (show (d:ℝ) ≠ 0 by positivity)]

lemma Missing.impossible (H : Missing A) : False := by
  obtain ⟨f,y,d,B,hf,hd,ha,hb,he⟩ := H.chart
  have hn := H.missing hf
  obtain ⟨g,hg,hg'⟩ := solved_correction H.toLaw hf hn hd ha hb he
  obtain ⟨h,hh,ht⟩ := correction_original hd hg hg'
  have hu : FiniteGerm (adjusted A f h) := hf.add ((H.toLaw.residual hf).mul hh)
  obtain ⟨s,hs,hw,hnt,hne⟩ := (ht.and ((H.toLaw.adjusted_defect hf hh hn).and
    (hn.and (H.missing hu)))).exists
  rw [hs,sub_self] at hw
  exact div_ne_zero hne hnt hw

/-- §9.1, bounded singular slope equation after dividing the height by time.
A solution exists in the field of convergent Puiseux germs itself. -/
theorem Law.exists_root (H : Law A) :
    ∃ f, FiniteGerm f ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f s = 0 := by
  by_contra he
  refine Missing.impossible (A := A) ⟨H,?_⟩
  intro f hf
  exact (finite_cases (H.residual hf).known).resolve_left (fun h => he ⟨f,hf,h⟩)

end Singular
end STLC3
