/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Starts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame

lemma RayHeight.Puiseux.cont_on {f : ℝ → ℝ} (h : RayHeight.Puiseux f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ContinuousOn f (Icc 0 r) := by
  obtain ⟨n,u,h⟩ := h
  have hn := h.pos
  have hc : Continuous (RayHeight.root n) :=
    continuous_id.rpow_const fun _ => Or.inr (by positivity)
  have ht := hc.tendsto 0
  rw [RayHeight.root_zero hn] at ht
  have he₀ : f 0 = u (RayHeight.root n 0) := by rw [h.origin,RayHeight.root_zero hn,h.zero]
  have hh := ht.eventually h.analytic.eventually_analyticAt
  filter_upwards [ray_local h.repr he₀,ray_local (hh.filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))) hh.self_of_nhds] with r he ha
  exact ContinuousOn.congr (f := fun p => u (RayHeight.root n p))
    (fun p hp => ((ha p hp).continuousAt.comp hc.continuousAt).continuousWithinAt) he

namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {k : ℚ} {η δ γ D : ℝ} {W : ℝ → ℝ}

variable {S U : ℝ → Set State} {s : State × ℝ} {M : Move}
    {N : ℕ} {H : A.Lifts}

namespace Lifts

def point (H : A.Lifts) (p : ℝ) := (A.atRay p (H.upper p),H.weight p)

@[simp] lemma point_zero (H : A.Lifts) : H.point 0 = 0 := by
  simp [point,H.top.1.zero,H.puiseux.zero,Prod.zero_eq_mk]

@[simp] lemma plane_point (H : A.Lifts) (p : ℝ) : A.frame.P (H.point p).1 = p • A.dir :=
  A.plane _ _

def starts (H : A.Lifts) (S : ℝ → Set State) (t : ℝ) :=
  S t ×ˢ {(0:ℝ)} ∪ H.point '' (Icc 0 t)

lemma initial (H : A.Lifts) : Starts (fun t => H.point '' Icc 0 t) := by
  have hf := H.top.1
  have hg := H.puiseux
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [hf.cont_on,hg.cont_on] with t ht ht'
    apply isCompact_Icc.image_of_continuousOn
    exact (A.frame.symm.continuous.comp_continuousOn
      ((continuousOn_id.smul continuousOn_const).prodMk ht)).prodMk ht'
  · obtain ⟨f,hf',_,he⟩ := hf.tame
    obtain ⟨g,hg',_,he'⟩ := hg.tame
    filter_upwards [he,he'] with t he he'
    have u := (A.ray_func.comp (Func.id.prod hf')).prod hg'
    have h := Func.snd (E := State × ℝ) (F := ℝ)
    apply ((((Func.const 0).le h).and (h.le (Func.const t))).and
      ((u.comp h).eq Func.fst)).ex.congr
    intro s
    exact exists_congr fun p => and_congr_right fun hp => by
      simp only [point,he p hp,he' p hp]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨0,left_mem_Icc.mpr (le_of_lt ht),H.point_zero⟩
  · refine Eventually.of_forall ?_
    rintro t _ ⟨p,hp,rfl⟩
    exact H.nonneg hp.1
  intro ε hε
  have hh := (A.frame.ray_continuous A.dir hf).tendsto.norm
  rw [A.frame.ray_zero A.dir hf,norm_zero] at hh
  have hu := hh.eventually_le_const hε
  filter_upwards [ray_local (hu.filter_mono nhdsWithin_le_nhds) hu.self_of_nhds] with t he
  rintro _ ⟨p,hp,rfl⟩
  simpa only [point,Frame.ray,atRay,abs_of_nonneg hp.1] using he p hp

lemma starts_ok (H : A.Lifts) (h : X.Sources S) (hi : Initial S) : Starts (H.starts S) :=
  (Starts.sources h hi).union H.initial

lemma start_point (H : A.Lifts) (S : ℝ → Set State) (hp : p ∈ Icc 0 t) :
    H.point p ∈ H.starts S t := .inr ⟨_,hp,rfl⟩

lemma start_source (H : A.Lifts) (hx : x ∈ S t) : (x,0) ∈ H.starts S t := .inl ⟨hx,rfl⟩
end Lifts

end Study
end System
end STLC3
