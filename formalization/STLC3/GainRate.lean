/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CorrectionTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

variable {ε : ℝ}

def rates (A : Study) (f : ℝ → ℝ) (ε p : ℝ) : Set ℝ :=
  {j | j = 0 ∨ ∃ z : ℝ × ℝ, z.1 ∈ Ioc 0 ε ∧ p ≤ 2*z.2 ∧ z.2 ≤ 2*p ∧
    j*z.1 = A.gainAt f z.1 p z.2}

def rate (A : Study) (f : ℝ → ℝ) (ε p : ℝ) := sSup (A.rates f ε p)

lemma rates_zero (A : Study) (f : ℝ → ℝ) (ε p : ℝ) : 0 ∈ A.rates f ε p := Or.inl rfl

lemma Valid.rate_func (h : A.Valid X) (hf : Func f) :
    Func (fun z : ℝ × ℝ => A.rate f z.1 z.2) := by
  have z := Func.fst (E := (ℝ × ℝ) × ℝ) (F := ℝ × ℝ)
  have p := Func.snd.comp (Func.fst.comp z)
  have e := Func.fst.comp (Func.fst.comp z)
  have j := Func.snd.comp z
  have t := Func.fst.comp (Func.snd (E := (ℝ × ℝ) × ℝ) (F := ℝ × ℝ))
  have q := Func.snd.comp (Func.snd (E := (ℝ × ℝ) × ℝ) (F := ℝ × ℝ))
  have ht := ((Func.const 0).lt t).and (t.le e)
  have hv := h.func.comp (t.prod ((p.prod q).prod ((hf.comp p).prod (hf.comp q))))
  have hm := (ht.and ((p.le ((Func.const 2).mul q)).and
    ((q.le ((Func.const 2).mul p)).and ((j.mul t).eq hv)))).ex
  have hh : Rel (fun z : (ℝ × ℝ) × ℝ => z.2 ∈ A.rates f z.1.1 z.1.2) :=
    (Func.snd.eq (Func.const 0)).or hm
  exact hh.sup

lemma rates_local (hf : Puiseux f) :
    ∃ g, Func g ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ ε, A.rates f ε p = A.rates g ε p := by
  obtain ⟨g,hg,_,he⟩ := hf.tame
  have ht : Tendsto (fun p : ℝ => 2*p) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Ioi 0))).const_mul (2:ℝ),eventually_mem_nhdsWithin.mono fun _ hp => mul_pos
      (by norm_num) hp⟩
  refine ⟨g,hg,?_⟩
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with p hp hp' ε
  change 0 < p at hp'
  ext j
  unfold rates
  simp only [mem_ofPred_eq]
  apply or_congr_right
  apply exists_congr
  rintro ⟨t,q⟩
  refine and_congr_right fun _ => and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  dsimp only at *
  rw [gainAt,gainAt,hp p ⟨hp'.le,by linarith⟩,hp q ⟨by linarith,h₂⟩]

lemma Valid.rate_order (h : A.Valid X) (hf : Puiseux f) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ), Vanishes (A.rate f ε)) ∨
      ∃ d k, ∀ᶠ ε in 𝓝[>] (0:ℝ), Laurent (A.rate f ε) d k := by
  obtain ⟨g,hg,he⟩ := rates_local (A := A) hf
  have hr := (field one).tuple_scalar (radius one)
  have hh := ((h.rate_func hg) (field one) ((param regular.point).prod hr)).scalar
  have hu : (field one).known (fun z : ℝ × ℝ => A.rate f z.1 z.2) := by
    apply (field one).congr hh
    rw [Filter.EventuallyEq,near,eventually_curry_iff]
    exact Eventually.of_forall fun ε => he.mono fun p hp => congrArg sSup (hp ε).symm
  rcases ramified hu with hz|⟨d,k,hk⟩
  · exact .inl (eventually_curry_iff.mp hz)
  exact .inr ⟨d,k,hk.laurent⟩
end Study
end System
end STLC3
