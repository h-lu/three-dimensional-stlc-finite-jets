/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreezeLayers
public import STLC3.RecordedFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param Tame
variable {B D n m : ℕ} {θ p : Times n} {h : Times D} {K c s ε : ℝ}
    {d : Fin D} {y : Fin D → ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0}
    {i : Fin n → Label m} {j : Label m} {P : Depot X} {Q : Depot Y} {v : Values n}


def Checks (B : ℕ) (d : Fin D) (F : Frame) (i : Fin n → Label m) (X : System m)
    (j : Label m) (θ : Times n) (z : Unknown D n) :=
  Evidence B d F i X j univ θ z.1 z.2 (z.1 d)

lemma checks_finite (B : ℕ) (d : Fin D) (F : Frame) (i : Fin n → Label m) (X : System m)
    (j : Label m) (θ : Times n) (h : Times D) (L : Plane →L[ℝ] ℝ) :
    FiniteAt (Checks B d F i X j θ) (h,(0,0,L,0)) := by
  let V := fun z : Unknown D n => z+(h,(0,0,L,0))
  have ha : AnalyticAt ℝ V 0 := analyticAt_id.fun_add analyticAt_const
  have hh := (analytic_fst _).comp ha
  have hv := (analytic_snd _).comp ha
  have hl := (analytic_fst _).comp hv
  have hz := (analytic_snd _).comp hv
  have hs := (analytic_fst _).comp hz
  have hg := (analytic_fst _).comp ((analytic_snd _).comp hz)
  have hd := (analytic_snd _).comp ((analytic_snd _).comp hz)
  have hρ := price_analytic (analyticAt_const (v := θ)) hh B
  exact (FiniteTest.const True).and
    ((FiniteTest.lt hl ((floor_analytic hh n).fun_pow 2)).and
      ((depth_test i _ hd B d).and
       (trial_test hs hg hl hρ hd (component hh d) (by simp) (by simp))))

/-- Only a subrelation of Checks is needed. It must contain every
solution with sufficiently small price, start and durations, uniformly
over all normals in the closed dual ball. -/
structure Model (B : ℕ) (d : Fin D) (F : Frame) (i : Fin n → Label m)
    (X : System m) (j : Label m) (b : ℝ≥0) (θ : Times n) where
  W : Unknown D n → Prop
  tame : Rel W
  valid : ∀ z, W z → Checks B d F i X j θ z
  contains : ∀ h, Valid h → ∀ᶠ ε in 𝓝 (0:ℝ), ∀ v : Values n, ‖v.2.2.1‖ ≤ b →
    Trial F i X j v.1 (prices B θ h) v.2.1 v.2.2.1 v.2.2.2 ε →
    Checks B d F i X j θ (h,v) → W (h,v)

lemma has_model (B : ℕ) (d : Fin D) (F : Frame) (i : Fin n → Label m)
    (X : System m) (j : Label m) (b : ℝ≥0) (θ : Times n) :
    Nonempty (Model B d F i X j b θ) := by
  let T := closedBall (0:Times D) 1
  let A := closedBall (0:Plane →L[ℝ] ℝ) (b:ℝ)
  let Z : Set (Unknown D n) := T ×ˢ ({0} ×ˢ ({0} ×ˢ (A ×ˢ {0})))
  have hc : IsCompact Z := (isCompact_closedBall _ _).prod
    (isCompact_singleton.prod (isCompact_singleton.prod
      ((isCompact_closedBall _ _).prod isCompact_singleton)))
  obtain ⟨W,hW,he,hw⟩ := finite_compact (P := Checks B d F i X j θ) hc (by
    rintro ⟨h,l,q,L,t⟩ ⟨_,(rfl : l = 0),(rfl : q = 0),_,(rfl : t = 0)⟩
    exact checks_finite _ _ _ _ _ _ _ _ _)
  refine ⟨⟨W,hW,he,?_⟩⟩
  intro u hu
  have hm : u ∈ T := by
    rw [show T = closedBall _ _ from rfl,mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
      rw [Real.norm_of_nonneg (hu k).1.le]; exact (hu k).2
  let G := fun z : (ℝ × State × Times n) × (Plane →L[ℝ] ℝ) =>
    (u,z.1.1,z.1.2.1,z.2,z.1.2.2)
  have ht := tube (K := A) (b := (0:ℝ × State × Times n))
    (P := fun z => Checks B d F i X j θ (G z) → W (G z))
    (isCompact_closedBall _ _) fun L hL =>
      (show ContinuousAt G (0,L) by unfold G; fun_prop).eventually
        (hw _ ⟨hm,rfl,rfl,hL,rfl⟩)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp ht
  filter_upwards [gt_mem_nhds hr] with ε hε v hv h
  have hx : dist ((v.1,v.2.1,v.2.2.2) : ℝ × State × Times n) 0 < r := by
    simp only [dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_of_nonneg h.price.1.le]
    exact ⟨h.price.2.trans hε,h.source.trans hε,h.bound.trans hε⟩
  exact hr' hx _ (by simpa [A] using hv)

end Hierarchy
end STLC3
