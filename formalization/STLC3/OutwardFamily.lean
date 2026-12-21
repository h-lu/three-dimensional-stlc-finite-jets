/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

variable {c : ℝ}

/-- Positive test at any fixed sufficiently small external budget. -/
lemma Upper.at_budget (hu : A.Upper f) (h : A.Range X R C b r)
    (hε : ε ∈ Ioc 0 r) (hf : ∀ p ∈ Icc 0 ε, |f p| ≤ r) :
    ∃ q ∈ Ioo 0 ε, ∃ d ∈ Ioc (0:ℝ) 1, 0 < A.outward f ε q d := by
  obtain ⟨s,⟨q,hq,d,hd,hg⟩,hs⟩ :=
    (hu.and_eventually (Ioo_mem_nhdsGT hε.1)).exists
  have hq' : q ∈ Ioo 0 ε := ⟨hq.1,hq.2.trans hs.2⟩
  have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)
  have ht := (mul_le_of_le_one_right hε.1.le hd.2).trans hε.2
  have hm := h.mono ⟨mul_nonneg hε.1.le hd.1.le,ht⟩
    ⟨mul_nonneg hs.1.le hd.1.le,mul_le_mul_of_nonneg_right hs.2.le hd.1.le⟩
    ⟨hp.1,hp.2.trans (hq'.2.le.trans hε.2)⟩ ⟨hq.1.le,hq'.2.le.trans hε.2⟩
    (hf _ ⟨hp.1,hp.2.trans hq'.2.le⟩) (hf _ ⟨hq.1.le,hq'.2.le⟩)
  exact ⟨q,hq',d,hd,hg.trans_le hm⟩

lemma small_shift (hf : Puiseux f) (hg : Puiseux g) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c ∈ Icc (-1:ℝ) 1, ∀ p ∈ Icc 0 ε, |f p+c*g p| ≤ r := by
  filter_upwards [small_height hf (half_pos hr),small_height hg (half_pos hr)]
    with ε hu hv c hc p hp
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have hh := mul_le_of_le_one_left (abs_nonneg (g p)) (abs_le.mpr hc)
  linarith only [hu p hp,hv p hp,hh]

lemma Valid.vary_func (h : A.Valid X) (hf : Func f) (hg : Func g) :
    Func (fun z : ℝ × ℝ × ℝ => A.outward (fun p => f p+z.1*g p) z.1 z.2.1 z.2.2) := by
  have ε := Func.fst (E := ℝ) (F := ℝ × ℝ)
  have v := Func.snd (E := ℝ) (F := ℝ × ℝ)
  have q := Func.fst.comp v
  have d := Func.snd.comp v
  have p := ((Func.const 1).sub d).mul q
  exact h.func.comp ((ε.mul d).prod ((p.prod q).prod
    (((hf.comp p).add (ε.mul (hg.comp p))).prod ((hf.comp q).add (ε.mul (hg.comp q))))))

/-- Vary the coefficient and the time budget together. -/
theorem vary_upper (ha : A.Valid X) (hf : Puiseux f) (hg : Puiseux g)
    (hu : ∀ c : ℝ, 0 < c → A.Upper (fun p => f p+c*g p)) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ q ∈ Ioo 0 ε, ∃ d ∈ Ioc (0:ℝ) 1,
      ε^n ≤ q ∧ 0 < A.outward (fun p => f p+ε*g p) ε q d := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  obtain ⟨u,hu',_,he⟩ := hf.tame
  obtain ⟨v,hv',_,he'⟩ := hg.tame
  have a := Func.fst (E := ℝ) (F := ℝ × ℝ)
  have w := Func.snd (E := ℝ) (F := ℝ × ℝ)
  have q := Func.fst.comp w
  have d := Func.snd.comp w
  have ht := (((Func.const 0).lt q).and (q.lt a)).and
    ((((Func.const 0).lt d).and (d.le (Func.const 1))).and
      ((Func.const 0).lt (ha.vary_func hu' hv')))
  obtain ⟨p,hp,hh⟩ := ht.select regular.point (by
    apply Eventually.frequently
    filter_upwards [he,he',small_shift hf hg h.radius,Ioo_mem_nhdsGT h.radius,
      Ioo_mem_nhdsGT one_pos] with ε h₁ h₂ hs hε hε'
    obtain ⟨q,hq,d,hd,hg⟩ := (hu ε hε.1).at_budget h ⟨hε.1,hε.2.le⟩
      (hs ε ⟨by linarith [hε'.1],hε'.2.le⟩)
    refine ⟨(q,d),hq,hd,?_⟩
    exact hg.trans_eq (outward_congr hq hd (fun x hx => by simp only [h₁ x hx,h₂ x hx,id])))
  obtain ⟨n,hn,hn'⟩ := positive_floor (Func.fst one hp).scalar (hh.mono fun _ h => h.1.1)
  refine ⟨n,hn,?_⟩
  filter_upwards [he,he',hh,hn'] with ε h₁ h₂ hh hn
  obtain ⟨hq,hd,hg⟩ := hh
  refine ⟨_,hq,_,hd,hn,?_⟩
  exact hg.trans_eq (outward_congr hq hd (fun x hx => by simp only [h₁ x hx,h₂ x hx,id]))

end Study
end System
end STLC3
