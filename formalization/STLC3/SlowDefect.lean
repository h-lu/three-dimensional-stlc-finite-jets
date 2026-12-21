/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

def deficit (H : ℝ → ℝ) (w : Space) := Singular.height H w.2.1 - w.2.2
def defect (v : Input m) (H : ℝ → ℝ) (w : Space) :=
  speed H w.2.1 * D.across v w - D.climb v w

lemma pair_lip (D : Channel F X i) (v : Input m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ S ∈ 𝓝 (0:Space), ∀ x t z y,
      (x,t,z) ∈ S → (x,t,y) ∈ S →
      |D.across v (x,t,z)-D.across v (x,t,y)| ≤ K*|z-y| ∧
      |D.climb v (x,t,z)-D.climb v (x,t,y)| ≤ K*|z-y| := by
  obtain ⟨K,S,hS,hl⟩ := (D.pair_an v).contDiffAt.exists_lipschitzOnWith
  refine ⟨K,K.coe_nonneg,S,hS,fun x t z y hz hy => ?_⟩
  have hh := lipschitzOnWith_iff_norm_sub_le.mp hl hz hy
  simpa [pair,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hh

variable {D}
lemma Along.defect_bound (h : D.Along v A H B) (hh : FiniteGerm H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in 𝓝 (0:Space), 0 < w.2.1 →
      w.1 ∈ uIcc (A w.2.1) (B w.2.1) →
      -K*|deficit H w| < D.defect v H w := by
  obtain ⟨K,hK,S,hS,hp⟩ := D.pair_lip v
  obtain ⟨q,hq⟩ := hh.speed_finite.finite
  have hs := hq.abs.eventually_le_const (lt_add_one |q|)
  let h₀ := fun t : ℝ => if 0 < t then Singular.height H t else 0
  have ht : Tendsto h₀ (𝓝 0) (𝓝 0) := by
    apply tendsto_def.mpr
    intro s hs
    filter_upwards [eventually_nhdsWithin_iff.mp (hh.height_limit.eventually_mem hs)] with t he
    change h₀ t ∈ s
    by_cases hp : 0 < t
    · simpa only [h₀,ite_eq_left hp] using! he hp
    simpa only [h₀,ite_eq_right hp] using! mem_of_mem_nhds hs
  have ha : Tendsto (fun w : Space => w.2.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp continuousAt_snd.tendsto
  have hu : Tendsto (fun w : Space => (w.1,w.2.1,h₀ w.2.1))
      (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (ha.prodMk_nhds (ht.comp ha))
  refine ⟨(|q|+1)*K+K,by positivity,?_⟩
  filter_upwards [hu.eventually_mem hS,eventually_mem_set.mpr hS,
    ha.eventually (eventually_nhdsWithin_iff.mp (h.and hs))] with w hu hw he ht hx
  rw [show h₀ w.2.1 = _ from ite_eq_left ht] at hu
  obtain ⟨hd,hq⟩ := he ht
  have hm := hd _ hx
  obtain ⟨hf,hg⟩ := hp _ _ _ _ hu hw
  have h₁ := mul_le_mul hq hf (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₁
  unfold deficit defect
  linarith only [hm,(abs_le.mp h₁).2,(abs_le.mp hg).1]


lemma deficit_derivative {γ : ℝ → Space}
    (hd : HasDerivAt γ (D.longitudinal v (γ s),D.pair v (γ s)) s)
    (ht : HasDerivAt (Singular.height H) (speed H (γ s).2.1) (γ s).2.1) :
    HasDerivAt (fun u => deficit H (γ u)) (D.defect v H (γ s)) s :=
  by
    have hh := ht.comp s hd.snd.fst
    exact hh.fun_sub hd.snd.snd

namespace Outward
variable (O : D.Outward v k c e) (hv : InCube v)
include O

lemma rising (ha : Outer k C A H) (hb : SmallEnd k B) (hg : D.Along v A H B) :
    ∃ K : ℝ, 0 ≤ K ∧ Rising (fun p => deficit H (D.track hv p)) K := by
  obtain ⟨K,hK,hh⟩ := hg.defect_bound ha.finite
  refine ⟨K,hK,?_⟩
  filter_upwards [O.inside hv ha hb,ArcFlow.at_axis (D.track_derivative hv),
    ArcFlow.at_axis ((D.track_limit hv).eventually hh)] with s hs hd hh
  filter_upwards [hs.2,hs.1.eventually ha.finite.velocity,hd,hh,
    hs.1.eventually_mem self_mem_nhdsWithin] with r hx ht hd hh hp he
  have hu := hh hp (mem_uIcc_of_ge hx.1.le hx.2.le)
  rw [abs_of_nonpos he,neg_mul_neg] at hu
  exact ⟨_,deficit_derivative (γ := fun u => D.track hv (u,r)) hd ht,hu⟩

theorem trial (ha : Outer k C A H) (hb : SmallEnd k B) (hg : D.Along v A H B) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      (D.track hv (s,r)).2.2 < Singular.height H (D.track hv (s,r)).2.1 := by
  obtain ⟨R,U,_,hU,_,hu,he⟩ := O.factors hv
  obtain ⟨K,hK,hh⟩ := O.rising hv ha hb hg
  have hz : AnalyticAt ℝ (fun p => (D.track hv p).2.2) 0 :=
    (analytic_snd _).comp ((analytic_snd _).comp (D.track_an hv))
  exact fixed_pass hU (hu.trans_gt O.rise) (he.mono fun _ h => h.2) ha.finite hz
    ((D.track_base hv).mono fun _ h => congrArg (fun w : Space => w.2.2) h) hK hh

end Outward

end Channel
end MonotoneChart
end STLC3
