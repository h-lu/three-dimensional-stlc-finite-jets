/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MovingSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

def movingImage (Z : Field) (z : ℝ × Times n) := push i X Z (z.2,f.stop z.1)

def normalizeMoving (Z : Field) (z : ℝ × Times n) :=
  (f.covector z.1 (f.movingImage Z z))⁻¹ • f.movingImage Z z

theorem movingImage_normalized {Z : Field} (hZ : AnalyticAt ℝ Z 0)
    (hn : f.covector 0 (Z 0) ≠ 0) : f.Normalized (f.normalizeMoving Z) := by
  have ha : AnalyticAt ℝ (f.movingImage Z) 0 := (push_analytic i X hZ).comp_of_eq
    ((analytic_snd _).prod (f.stop_analytic.comp (f := Prod.fst) (x := (0:ℝ × Times n)) (analytic_fst _))) (Prod.ext rfl f.stop_zero)
  have he : f.movingImage Z 0 = Z 0 := by
    unfold movingImage
    rw [Prod.fst_zero,stop_zero]
    exact (push_id i X Z).self_of_nhds
  have hh := analytic_eval (f.covector_analytic.comp (f := Prod.fst)
    (x := (0 : ℝ × Times n)) (analytic_fst _)) ha
  have hp : f.covector (0:ℝ × Times n).1 (f.movingImage Z 0) ≠ 0 := by rwa [he]
  refine ⟨(hh.inv hp).fun_smul ha,?_⟩
  filter_upwards [hh.continuousAt.eventually_ne hp] with z hz
  rw [normalizeMoving,map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hz

def movingRow (s : ℝ) (j : Fin n) := row i X (f.covector s) (f.dur s,f.stop s) j

lemma movingRow_analytic (j : Fin n) : AnalyticAt ℝ (fun s => f.movingRow s j) 0 := by
  have ha := (column_analytic i X j).fderiv.comp_of_eq (f.dur_analytic.prod f.stop_analytic)
    (Prod.ext f.dur_zero f.stop_zero)
  let R := (ContinuousLinearMap.compL ℝ State (Times n × State) State).flip
    (ContinuousLinearMap.inr ℝ _ _)
  exact ((ContinuousLinearMap.compL ℝ State State ℝ).analyticAt_bilinear _).comp
    (f.covector_analytic.prod ((R.analyticAt _).comp ha))

lemma movingRow_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, ‖f.movingRow s j‖ ≤ C := by
  let C := ∑ j, ‖f.movingRow 0 j‖ + 1
  have h₀ : 0 ≤ C := by unfold C; positivity
  refine ⟨C,h₀,eventually_all.mpr fun j => ?_⟩
  exact (f.movingRow_analytic j).continuousAt.tendsto.norm.eventually_le_const
    ((Finset.single_le_sum (f := fun k => ‖f.movingRow 0 k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans_lt (lt_add_one _))


variable {f} {Z : ℝ × Times n → State}

/-- The estimate is simultaneous in all ordered pairs and all admissible
coefficient choices. In particular Σ and M can be chosen after s. -/
theorem Realizes.upper (htest : f.Realizes P Q b c) (h : f.Normalized Z) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ h : f.moving.Regular i X (f.center s),
      ∀ {α : Type} [Fintype α] [LinearOrder α] (P : Pairs α (Fin n)) (S M : ℝ),
        P.Coefficients (f.toll s) R S M →
        (∀ a, f.Live (P.i a) ∧ f.Live (P.j a)) →
        (∀ a, ∃ t : ℝ, (f.extended s h).D (P.vector (f.extended s h) a) =
          t • f.columnK Z s (P.i a)) →
        ∀ x : EuclideanSpace ℝ α,
          (f.extended s h).H (P.combine (f.extended s h) x) (P.combine (f.extended s h) x) ≤
            (∑ a, (x a)^2 * P.diag (f.extended s h) a) + Pairs.loss α C * M * S * ‖x‖^2 := by
  obtain ⟨U,hU,hu⟩ := f.rate_bound
  obtain ⟨V,_,hv⟩ := f.movingRow_bounds
  obtain ⟨W,_,hw⟩ := h.bounds
  obtain ⟨_,_,ht⟩ := f.speed_bound
  let C := max (max R U) (max V W)
  have h₁ : R ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : U ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : V ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : W ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc : 1 ≤ C := by linarith
  refine ⟨C,hc,?_⟩
  filter_upwards [htest.charges,f.toll_pos,f.small_speed hc,hu,
    hv.filter_mono nhdsWithin_le_nhds,hw,ht] with s hch hp hs hr hrow hk hb
  intro h α _ _ P S M ha hl he x
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := hs
  have hspeed (j) := (hb j).2.2.1
  exact Pairs.upper (P := P) (A := f.extended s h) (l := f.toll s) (dl := f.rate s)
    (W := radial f.covector s) (w := f.covector s) (k := f.columnK Z s)
    (dk := increment (atCut Z f.dur s)) (k₀ := atCut Z f.dur s 0) (live := f.Live)
    (ha.mono h₁) hc (fun j => (hp.1 j).le) hp.2
    (fun j => (hr j).2.2.1) (fun j => (hr j).2.1.trans
      (mul_le_mul_of_nonneg_right (hU.trans h₂) (hr j).2.2.1))
    (fun j => (hr j).2.2.2.trans (mul_le_mul_of_nonneg_right h₂ (hp.1 j).le))
    hspeed ht₁ ht₂ (fun j => (hrow j).trans h₃) ht₃ ht₄
    (fun j => (hk j).1.trans h₄)
    (fun j => (hk j).2.1.trans (mul_le_mul_of_nonneg_right h₄ (hspeed j)))
    (telescope (atCut Z f.dur s)) (hch h).1 (hch h).2 hl (fun j => (hk j).2.2) he x


end Hierarchy.Family
end STLC3
