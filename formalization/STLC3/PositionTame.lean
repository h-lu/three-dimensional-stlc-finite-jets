/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Rel.frequent {P : E → Prop} (h : Rel P) {x : ℝ → E}
    (hx : one.Tuple x) (he : ∃ᶠ s in 𝓝[>] (0:ℝ), P (x s)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), P (x s) := by
  obtain ⟨b,hb⟩ := h one hx
  obtain ⟨t,ht,he⟩ := (he.and_eventually hb).exists
  exact hb.mono fun _ hs => hs.mpr (he.mp ht)

lemma Rel.fronts {P : E × ℝ → Prop} (h : Rel P) :
    ∃ s : Finset (E → ℝ), (∀ f ∈ s, Func f) ∧
      ∀ x y, y ∈ frontier {v | P (x,v)} → ∃ f ∈ s, y = f x := by
  classical
  obtain ⟨n,f,hf,he⟩ := h.boundary_list
  refine ⟨Finset.univ.image f,?_,fun x y hy => ?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact hf i
  obtain ⟨i,hi⟩ := he x y hy
  exact ⟨_,Finset.mem_image_of_mem f (Finset.mem_univ i),hi⟩

end Tame

namespace Position
open Tame Tame.Radius Singular RayHeight
variable {l u a b x y z t v w C M : ℝ} {f g h : ℝ → ℝ}

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

variable {α β : ℝ → ℝ}

def derivative (k : Kernel) (p : (ℝ × ℝ) × ℝ) := deriv (row k p.1.1 p.1.2) p.2

lemma deriv_func (hk : Func k) : Func (derivative k) := hk.deriv Func.fst Func.snd

lemma valid_rel (hk : Func k) (hl : Func L) (hu : Func U) (hχ : Func χ) :
    Rel (Valid k L U χ) :=
  (((hl.comp Func.fst).le hχ).and (hχ.le (hu.comp Func.fst))).and
    (((deriv_func hk).comp (Func.id.prod hχ)).eq (Func.const 0))

def criticalValue (k : Kernel) (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := k (p,χ p)

lemma smooth_rel (hk : Func k) (hχ : Func χ) : Rel (Smooth k χ) :=
  (hχ.differentiableAt Func.fst Func.snd).and
    ((hk.comp (Func.id.prod hχ)).differentiableAt Func.fst Func.snd)

lemma down_rel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ × ℝ} {x y : E → ℝ} (hk : Func k) (hp : Func p) (hx : Func x) (hy : Func y) :
    Rel (fun s => Down (row k (p s).1 (p s).2) (x s) (y s)) := by
  have r := Func.snd (E := E) (F := ℝ)
  have d := (deriv_func hk).comp ((hp.comp Func.fst).prod r)
  have X := hx.comp (Func.fst (F := ℝ))
  have Y := hy.comp (Func.fst (F := ℝ))
  exact ((hy.le hx).and (((Y.lt r).and (r.lt X)).imp ((Func.const 0).le d)).univ).or
    ((hx.le hy).and (((X.lt r).and (r.lt Y)).imp (d.le (Func.const 0))).univ)

lemma smooth_near (hk : Func k) (hχ : Func χ) (t v : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Smooth k χ (t,v+s) := by
  have hc : Func (criticalValue k χ) := hk.comp (Func.id.prod hχ)
  filter_upwards [hχ.right_analytic t v,hc.right_analytic t v] with s hs hc
  exact ⟨hs.differentiableAt,hc.differentiableAt⟩

end Position
end STLC3
