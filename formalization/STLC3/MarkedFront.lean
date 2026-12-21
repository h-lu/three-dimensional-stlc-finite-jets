/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayLift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame RayHeight
variable {m n : ℕ} {X : System m} {F : Frame} {e : Plane} {f g : ℝ → ℝ}
    {R a : ℝ} {L : Axis}

namespace System.Ray
variable {q γ : ℝ → State}

def arc (q : ℝ → State) (t : ℝ) := q '' Icc 0 t

lemma arc_tame (h : AnalyticAt ℝ q 0) : Fibres (arc q) := by
  obtain ⟨g,hg,he⟩ := analytic_germ h
  have hx := Func.fst (E := ℝ × State) (F := ℝ)
  have ht := Func.snd (E := ℝ × State) (F := ℝ)
  have hp := (((Func.const 0).le ht).and (ht.le (Func.fst.comp hx))).and
    ((hg.comp ht).eq (Func.snd.comp hx))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨_,hp.ex,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht a
  apply exists_congr
  intro s
  have hev (hs : s ∈ Icc 0 t) : q s = g s :=
    hd s (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hs.2.trans_lt ht.2)
  exact ⟨fun hv => ⟨hv.1,(hev hv.1).symm.trans hv.2⟩,fun hv => ⟨hv.1,(hev hv.1).trans hv.2⟩⟩

lemma arc_initial (h : AnalyticAt ℝ q 0) (hz : q 0 = 0) : Initial (arc q) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp h.eventually_analyticAt
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  refine ⟨isCompact_Icc.image_of_continuousOn ?_,0,left_mem_Icc.mpr ht.1.le,hz⟩
  intro s hs
  exact (hd s (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
                  exact hs.2.trans_lt ht.2)).continuousAt.continuousWithinAt

lemma arc_front (h : AnalyticAt ℝ q 0) (hz : q 0 = 0) {C : ℝ} (hc : 0 < C)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ t d, X.Route L R 0 (q s) t d ε ∧ t+d ≤ C*s) : X.Front L R (arc q) := by
  obtain ⟨D,hd,hb⟩ := linear_at_zero h hz
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and (hb.filter_mono nhdsWithin_le_nhds))
  refine ⟨arc_tame h,C+D,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rintro _ ⟨s,hs,rfl⟩
  have ht' := ht.1
  rcases hs.1.eq_or_lt with hs'|hs'
  · rw [← hs',hz,norm_zero]
    exact ⟨by positivity,fun ε hε => ⟨0,0,(Route.refl _).enlarge hε.le,
      by rw [zero_add]; positivity⟩⟩
  obtain ⟨hm,hb'⟩ := hu ⟨hs',hs.2.trans_lt ht.2⟩
  rw [Real.norm_of_nonneg hs'.le] at hb'
  refine ⟨by linarith [mul_le_mul_of_nonneg_left hs.2 hd.le,mul_pos hc ht'],?_⟩
  intro ε hε
  obtain ⟨τ,d,hr,hh⟩ := hm ε hε
  exact ⟨τ,d,hr,by linarith [mul_le_mul_of_nonneg_left hs.2 hc.le,mul_pos hd ht']⟩

/-- A marked Puiseux lift can be included as an entire initial arc. -/
theorem Marked.front (h : Marked X L R (F.ray e f)) (hf : Puiseux f) :
    ∃ (n : ℕ) (γ : ℝ → State), 0 < n ∧ AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), γ r = F.ray e f (r^n)) ∧
      X.Front L R (arc γ) ∧ Initial (arc γ) := by
  obtain ⟨n,_,hn,C,hc,he⟩ := h
  obtain ⟨k,hk,γ,hγ,hz,hg⟩ := F.ray_curve e hf hn
  refine ⟨k*n,γ,Nat.mul_pos hk hn,hγ,hz,?_,arc_front hγ hz hc ?_,arc_initial hγ hz⟩
  · exact hg.mono fun s hs => by rw [pow_mul]; exact hs.symm
  filter_upwards [hg,(Param.pow_near hk).eventually he,Ioo_mem_nhdsGT zero_lt_one]
    with s hs he ht ε hε
  obtain ⟨t,d,hr,_,hd⟩ := he ε hε
  rw [hs] at hr
  exact ⟨t,d,hr,hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one ht.1.le ht.2.le hk.ne') hc.le)⟩
end System.Ray
end STLC3
