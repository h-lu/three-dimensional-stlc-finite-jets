/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


lemma radial_map {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : ℝ → E} (L : E →L[ℝ] H)
    (h : AnalyticAt ℝ g 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), radial (fun t => L (g t)) s = L (radial g s) := by
  filter_upwards [h.eventually_analyticAt] with s hs
  have hd : HasDerivAt (fun t => L (g t)) (L (deriv g s)) s :=
    L.hasFDerivAt.comp_hasDerivAt s hs.differentiableAt.hasDerivAt
  rw [radial,hd.deriv,radial,map_smul]


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f}
namespace Visit
variable (w : f.Visit)

variable {M N : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

def plane (s : ℝ) : Plane := F.P (w.q s)

lemma plane_analytic : AnalyticAt ℝ w.plane 0 := (F.P.analyticAt _).comp w.q_analytic
lemma plane_zero : w.plane 0 = 0 := by simp [plane,w.q_zero]

lemma arc (h : f.Realizes G.left G.right b c) (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) :
    Nonempty (RadialArc w.plane) :=
  RadialArc.exists_of_arc w.plane_analytic w.plane_zero (w.nonzero h hc hb hB)

lemma q_limit : Tendsto w.q (𝓝[>] 0) (𝓝 0) := by
  simpa only [w.q_zero] using w.q_analytic.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

lemma raised_limit : Tendsto w.raised (𝓝[>] 0) (𝓝 0) := by
  simpa only [w.raised_zero] using w.raised_analytic.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

lemma projected :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial w.plane s = F.P (radial w.q s) ∧
      radial w.plane s = F.P (radial w.raised s) := by
  have he : w.plane = fun t => F.P (w.raised t) := funext fun t => (w.raised_P t).symm
  exact ((radial_map F.P w.q_analytic).and (he.symm ▸ radial_map F.P w.raised_analytic)).filter_mono
    nhdsWithin_le_nhds

variable (A : RadialArc w.plane)

lemma horizontal_tangent :
    Tendsto (fun s => (radial A.r s)⁻¹ • F.P (radial w.raised s)) (𝓝[>] (0:ℝ)) (𝓝 A.direction) :=
  A.tangent.congr' (w.projected.mono fun _ h => congrArg _ h.2)

lemma height_deriv (h : f.Realizes G.left G.right b c) (hb : 0 < b) (ha : α ≤ 2*b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      |F.Z (radial w.q s)| ≤ 3*b*radial A.r s ∧
      |F.Z (radial w.raised s)| ≤ 3*b*radial A.r s := by
  have hl {g : ℝ → State} (hg : AnalyticAt ℝ g 0)
      (hs : ∀ᶠ s in 𝓝[>] (0:ℝ), |F.Z (g s)| ≤ 2*b*‖w.plane s‖) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), |F.Z (radial g s)| ≤ 3*b*radial A.r s := by
    have hb' : 0 < (b:ℝ) := hb
    have hw := A.radius.radial_compare (norm_ne_zero_iff.mpr A.ne) A.pos
      (f := fun t => F.Z (g t)) ((F.Z.analyticAt _).comp hg) (C := 2*b) (by
        filter_upwards [hs,A.eq] with s h₁ h₂
        rwa [h₂,Real.norm_eq_abs,Real.norm_of_nonneg (norm_nonneg _)]) (D := 3*b) (by linarith)
    filter_upwards [hw,A.outward,(radial_map F.Z hg).filter_mono nhdsWithin_le_nhds]
      with s h₁ h₂ h₃
    rw [h₃,Real.norm_eq_abs,Real.norm_of_nonneg h₂.le] at h₁
    exact h₁.le
  exact (hl w.q_analytic ((w.small h hb ha).mono fun _ hs => hs.1)).and
    (hl w.raised_analytic ((w.small h hb ha).mono fun _ hs => hs.2.1))

end Visit
end Hierarchy.Family
end STLC3
