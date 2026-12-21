/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightTame

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame RayHeight
variable {m n : ℕ} {X : System m} {F : Frame} {e : Plane} {f g : ℝ → ℝ}
    {R a : ℝ} {L : Axis}

lemma ray_local {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0:ℝ), P r) (h₀ : P 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 r, P p := by
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr p hp
  rcases hp.1.eq_or_lt with he|he
  · rwa [← he]
  exact hs ⟨he,hp.2.trans_lt hr.2⟩

namespace Frame

def ray (F : Frame) (e : Plane) (f : ℝ → ℝ) (r : ℝ) := F.point (r • e) (f |r|)

lemma ray_func (F : Frame) (e : Plane) (hf : Func f) : Func (F.ray e f) :=
  (Func.linear F.symm.toContinuousLinearMap).comp
    ((Func.id.smul (Func.const e)).prod (hf.comp Func.id.abs))

@[simp] lemma flip_ray (F : Frame) (e : Plane) (f : ℝ → ℝ) :
    F.flip.ray e (fun r => -f r) = F.ray e f := by
  ext r
  simp [ray]

@[simp] lemma ray_P (F : Frame) (e : Plane) (f : ℝ → ℝ) (r : ℝ) :
    F.P (F.ray e f r) = r • e := by simp [ray]

lemma ray_Z (F : Frame) (e : Plane) (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    F.Z (F.ray e f r) = f r := by simp [ray,abs_of_nonneg hr]

lemma ray_zero (F : Frame) (e : Plane) (hf : Puiseux f) : F.ray e f 0 = 0 := by
  simp [ray,point,hf.zero,show ((0:Plane),(0:ℝ)) = 0 from rfl]

lemma ray_continuous (F : Frame) (e : Plane) (hf : Puiseux f) :
    ContinuousAt (F.ray e f) 0 := by
  obtain ⟨n,u,h⟩ := hf
  have hr : ContinuousAt (root n) 0 :=
    Real.continuousAt_rpow_const _ _ (.inr (by positivity))
  have hv : ContinuousAt (fun r : ℝ => root n |r|) 0 :=
    hr.comp_of_eq continuousAt_id.abs abs_zero
  have hu := h.analytic.continuousAt.comp_of_eq hv (by simp [root_zero h.pos])
  have hh : ContinuousAt (fun r : ℝ => f |r|) 0 := by
    apply hu.congr
    obtain ⟨η,hη,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.repr
    filter_upwards [ball_mem_nhds (0:ℝ) hη] with r hr
    rw [mem_ball,Real.dist_eq,sub_zero] at hr
    rcases (abs_nonneg r).eq_or_lt with he|he
    · simp [← he,root_zero h.pos,h.origin,h.zero]
    exact (hd ⟨he,hr⟩).symm
  exact F.symm.continuous.continuousAt.comp
    ((continuousAt_id.smul (continuousAt_const (y := e))).prodMk_nhds hh)

lemma ray_curve (F : Frame) (e : Plane) (hf : Puiseux f) (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ ∃ γ : ℝ → State, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), F.ray e f ((s^k)^n) = γ s := by
  obtain ⟨k,u,h⟩ := hf
  have hu := h.refine_by hn
  let γ := fun s : ℝ => F.point (s^(k*n) • e) (u (s^n))
  refine ⟨k,h.pos,γ,?_,?_,?_⟩
  · exact (F.symm.toContinuousLinearMap.analyticAt _).comp
      (((analyticAt_id.fun_pow (k*n)).smul analyticAt_const).prod hu.analytic)
  · simp [γ,point,hn.ne',h.pos.ne',h.zero,show ((0:Plane),(0:ℝ)) = 0 from rfl]
  filter_upwards [hu.eq,self_mem_nhdsWithin] with s he hp
  change 0 < s at hp
  simp only [γ,ray,← pow_mul,abs_of_nonneg (pow_nonneg hp.le _),he]

end Frame
end STLC3
