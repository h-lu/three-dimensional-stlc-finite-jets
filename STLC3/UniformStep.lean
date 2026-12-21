/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerCorner
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {ε : ℝ} {k j : ℚ}

def stepTest (A : Study) (f : ℝ → ℝ) (j : ℚ) (ε p t : ℝ) :=
  ∃ q : ℝ, t ≤ ε ∧ p ≤ 2*q ∧ q ≤ 2*p ∧
    (if 0 < p then p^(j:ℝ) else 0)*t < A.gainAt f t p q

def bandSteps (A : Study) (f : ℝ → ℝ) (j : ℚ) (ε p : ℝ) :=
  ∃ b : ℝ, 0 < b ∧ ∀ x ∈ Icc p (4*p), ∃ t, b ≤ t ∧ A.stepTest f j ε x t

lemma Valid.step_rel (h : A.Valid X) (hf : Func f) (j : ℚ) :
    Rel (fun z : (ℝ × ℝ) × ℝ => A.stepTest f j z.1.1 z.1.2 z.2) := by
  have a := Func.fst (E := (ℝ × ℝ) × ℝ) (F := ℝ)
  have q := Func.snd (E := (ℝ × ℝ) × ℝ) (F := ℝ)
  have t := Func.snd.comp a
  have p := Func.snd.comp (Func.fst.comp a)
  have e := Func.fst.comp (Func.fst.comp a)
  have h₁ := (((rational_func j).comp p).mul t).lt
    (h.func.comp (t.prod ((p.prod q).prod ((hf.comp p).prod (hf.comp q)))))
  exact ((t.le e).and ((p.le ((Func.const 2).mul q)).and
    ((q.le ((Func.const 2).mul p)).and h₁))).ex

lemma Valid.band_rel (h : A.Valid X) (hf : Func f) (j : ℚ) :
    Rel (fun z : ℝ × ℝ => A.bandSteps f j z.1 z.2) := by
  have u := Func.fst (E := (ℝ × ℝ) × ℝ) (F := ℝ)
  have x := Func.snd (E := (ℝ × ℝ) × ℝ) (F := ℝ)
  have p := Func.snd.comp (Func.fst.comp u)
  have e := Func.fst.comp (Func.fst.comp u)
  have b := Func.snd.comp u
  have v := Func.fst (E := ((ℝ × ℝ) × ℝ) × ℝ) (F := ℝ)
  have hv := (((b.comp v).le Func.snd).and ((h.step_rel hf j).comp
    (((e.prod x).comp v).prod Func.snd))).ex
  have hx := ((p.le x).and (x.le ((Func.const 4).mul p))).imp hv
  exact (((Func.const 0).lt Func.snd).and hx.univ).ex

lemma Valid.annuli (h : A.Valid X) (hf : Func f) (j : ℚ)
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝[>] (0:ℝ),
      ∃ t, 0 < t ∧ A.stepTest f j ε p t) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc 0 (ε^n), A.bandSteps f j ε p := by
  apply (h.band_rel hf j).power_corner
  filter_upwards [he] with ε hε
  have ht : Rel (fun z : ℝ × ℝ => A.stepTest f j ε z.1 z.2) :=
    (h.step_rel hf j).comp (((Func.const ε).prod Func.fst).prod Func.snd)
  exact ht.annulus (by norm_num : (0:ℝ)<4) hε

lemma HasRate.steps (h : A.HasRate f k) (ha : A.Valid X) (hf : Puiseux f) (hj : k < j) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc 0 (ε^n), A.bandSteps f j ε p := by
  obtain ⟨g,hg,_,he⟩ := hf.tame
  obtain ⟨δ,hδ,he'⟩ := (eventually_mem_nhdsWithin.and he).exists
  change 0 < δ at hδ
  have hgg : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝[>] (0:ℝ),
      ∃ t, 0 < t ∧ A.stepTest g j ε p t := by
    filter_upwards [h.gain hj] with ε hε
    filter_upwards [hε,Ioo_mem_nhdsGT (half_pos hδ)] with p hp hp'
    obtain ⟨q,t,ht,h₁,h₂,hh⟩ := hp
    rw [gainAt,he' p ⟨hp'.1.le,by linarith [hp'.2]⟩,
      he' q ⟨by linarith [hp'.1],by linarith [hp'.2]⟩] at hh
    exact ⟨t,ht.1,q,ht.2,h₁,h₂,by rw [ite_eq_left hp'.1]; exact hh⟩
  obtain ⟨n,hn,hu⟩ := ha.annuli hg j hgg
  refine ⟨n,hn,?_⟩
  filter_upwards [hu,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
    Ioo_mem_nhdsGT (by positivity : 0 < δ/8)] with ε hε hε' hε'' p hp
  obtain ⟨b,hb,hm⟩ := hε p hp
  have hp' := hp.2.trans (pow_le_of_le_one hε'.1.le hε'.2.le hn.ne')
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain ⟨t,ht,q,ht',hq,hq',hh⟩ := hm x hx
  refine ⟨t,ht,q,ht',hq,hq',?_⟩
  rw [gainAt,he' x ⟨hp.1.le.trans hx.1,by linarith [hx.2,hε''.2]⟩,
    he' q ⟨by linarith [hp.1,hx.1],by linarith [hx.2,hε''.2]⟩]
  exact hh
end Study
end System
end STLC3
