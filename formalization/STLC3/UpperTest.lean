/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestRoute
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

open Tame.Radius

def outward (A : Study) (f : ℝ → ℝ) (ε q d : ℝ) :=
  A.value (ε*d) ((1-d)*q) q (f ((1-d)*q)) (f q)

def Upper (A : Study) (f : ℝ → ℝ) :=
  ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ q ∈ Ioo 0 ε, ∃ d ∈ Ioc (0:ℝ) 1, 0 < A.outward f ε q d

def Lower (A : Study) (f : ℝ → ℝ) := A.flip.Upper (fun r => -f r)

def Neutral (A : Study) (f : ℝ → ℝ) := ¬A.Upper f ∧ ¬A.Lower f

lemma lower_iff : A.Lower f ↔
    ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ q ∈ Ioo 0 ε, ∃ d ∈ Ioc (0:ℝ) 1,
      0 < A.value (ε*d) q ((1-d)*q) (f q) (f ((1-d)*q)) := by
  simp only [Lower,Upper,outward,value_flip]

lemma Neutral.flip (h : A.Neutral f) : A.flip.Neutral (fun r => -f r) := by
  exact ⟨h.2,by simpa [Lower] using h.1⟩

lemma Valid.outward_func (h : A.Valid X) (hf : Func f) :
    Func (fun z : ℝ × ℝ × ℝ => A.outward f z.1 z.2.1 z.2.2) := by
  have v := Func.snd (E := ℝ) (F := ℝ × ℝ)
  have q := Func.fst.comp v
  have d := Func.snd.comp v
  have p := ((Func.const 1).sub d).mul q
  exact h.func.comp ((Func.fst.mul d).prod ((p.prod q).prod ((hf.comp p).prod (hf.comp q))))

lemma outward_congr {ε : ℝ} (hq : q ∈ Ioo 0 ε) (hd : d ∈ Ioc (0:ℝ) 1)
    (he : ∀ p ∈ Icc 0 ε, f p = g p) :
    A.outward f ε q d = A.outward g ε q d := by
  have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)
  rw [outward,outward,he _ ⟨hp.1,hp.2.trans hq.2.le⟩,he q ⟨hq.1.le,hq.2.le⟩]

/-- Select both the outer radius and the relative step. The latter
can tend to zero at a different rate, or can be identically one. -/
theorem Upper.select (hu : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) :
    ∃ q d j : ℝ → ℝ, one.known q ∧ one.known d ∧ one.known j ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), q ε ∈ Ioo 0 ε ∧ d ε ∈ Ioc (0:ℝ) 1 ∧
        0 < j ε ∧ j ε ≤ ε ∧ j ε < A.outward f ε (q ε) (d ε) := by
  obtain ⟨g,hg,_,he⟩ := hf.tame
  have u := Func.fst (E := ℝ) (F := ℝ × ℝ)
  have v := Func.snd (E := ℝ) (F := ℝ × ℝ)
  have q := Func.fst.comp v
  have d := Func.snd.comp v
  have hj := ha.outward_func hg
  have ht := (((Func.const 0).lt q).and (q.lt u)).and
    ((((Func.const 0).lt d).and (d.le (Func.const 1))).and ((Func.const 0).lt hj))
  obtain ⟨p,hp,hp'⟩ := ht.select regular.point ((hu.and_eventually he).mono fun ε h => by
    obtain ⟨⟨r,hr,s,hs,hj⟩,hh⟩ := h
    rw [outward_congr hr hs hh] at hj
    exact ⟨(r,s),hr,hs,hj⟩)
  have hq := (Func.fst one hp).scalar
  have hd := (Func.snd one hp).scalar
  have hz := (hj one (regular.point.prod hp)).scalar
  have hh := one.div hz (one.const 2)
  let y := fun ε => A.outward g ε (p ε).1 (p ε).2 / 2
  have hm : one.known (fun ε => min ε (y ε)) := by
    rcases one.dichotomy identity hh with h|h
    · exact one.congr identity (h.mono fun _ hx => (min_eq_left hx).symm)
    exact one.congr hh (h.mono fun _ hx => (min_eq_right hx.le).symm)
  refine ⟨_,_,_,hq,hd,hm,?_⟩
  filter_upwards [hp',he,self_mem_nhdsWithin] with ε hε he hε'
  obtain ⟨h₁,h₂,h₃⟩ := hε
  refine ⟨h₁,h₂,lt_min hε' (half_pos h₃),min_le_left _ _,?_⟩
  rw [outward_congr (ε := ε) h₁ h₂ he]
  exact (min_le_right _ _).trans_lt (half_lt_self h₃)
end Study
end System
end STLC3
