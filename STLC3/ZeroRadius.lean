/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Step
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
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

theorem zero_radius (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall) :
    ∀ᶠ z in H.band, A.value z.1.1 0 z.1.2 0 z.2 ≤ 0 ∧
      A.value z.1.1 z.1.2 0 z.2 0 ≤ 0 := by
  have p := Func.fst (E := ℝ × ℝ) (F := ℝ)
  have t := Func.fst.comp p
  have r := Func.snd.comp p
  have z := Func.snd (E := ℝ × ℝ) (F := ℝ)
  have h₁ : Rel (fun z : BandPoint => A.value z.1.1 0 z.1.2 0 z.2 ≤ 0) :=
    (ha.func.comp (t.prod (((Func.const 0).prod r).prod ((Func.const 0).prod z)))).le (Func.const 0)
  have h₂ : Rel (fun z : BandPoint => A.value z.1.1 z.1.2 0 z.2 0 ≤ 0) :=
    (ha.func.comp (t.prod ((r.prod (Func.const 0)).prod (z.prod (Func.const 0))))).le (Func.const 0)
  apply Eventually.and
  · rcases H.band_fixed_rel ha hc h₁ with h|h
    · exact h
    obtain ⟨i,hi⟩ := (on_D h).exists
    exfalso
    suffices hm : A.Upper (H.D i) from hm.not_lower ha (H.puiseuxD i) ho hX hfail (H.lower i)
    apply Eventually.frequently
    filter_upwards [hi,self_mem_nhdsWithin] with ε he hε
    obtain ⟨r,hh,hr⟩ := (he.and (Ioo_mem_nhdsGT hε)).exists
    refine ⟨r,hr,1,right_mem_Ioc.mpr one_pos,?_⟩
    rw [outward,mul_one,sub_self,zero_mul,(H.puiseuxD i).zero]
    exact not_le.mp hh
  rcases H.band_fixed_rel ha hc h₂ with h|h
  · exact h
  obtain ⟨i,hi⟩ := (on_U h).exists
  exfalso
  apply (H.upper i).not_lower ha (H.puiseuxU i) ho hX hfail
  rw [lower_iff]
  apply Eventually.frequently
  filter_upwards [hi,self_mem_nhdsWithin] with ε he hε
  obtain ⟨r,hh,hr⟩ := (he.and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨r,hr,1,right_mem_Ioc.mpr one_pos,?_⟩
  rw [mul_one,sub_self,zero_mul,(H.puiseuxU i).zero]
  exact not_le.mp hh

theorem positive_inner (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall) :
    ∀ᶠ n in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ ε ∈ Icc 0 t, ∀ Δ ∈ Ioc (0:ℝ) 1, Cut.StrictStep H n r ε Δ → 0 < (1-Δ)*r := by
  have hh := H.zero_radius ha hc ho hX hfail
  obtain ⟨R,C,b,s,hw⟩ := ha.range
  filter_upwards [on_U hh,on_D hh] with n hu hl
  filter_upwards [hu,hl,Ioo_mem_nhdsGT hw.radius] with t hu hl ht
  have ht' : t ∈ Icc 0 s := ⟨ht.1.le,ht.2.le⟩
  filter_upwards [hu,hl,Ioo_mem_nhdsGT hw.radius,small_height (H.puiseuxU n) hw.radius,
    small_height (H.puiseuxD n) hw.radius] with r hu hl hr hu' hl' ε he Δ hΔ hj
  rcases hΔ.2.eq_or_lt with h|h
  · subst Δ
    have hr' : r ∈ Icc 0 s := ⟨hr.1.le,hr.2.le⟩
    have hz : |(0:ℝ)| ≤ s := by simpa using hw.radius.le
    simp only [Cut.StrictStep,outward,mul_one,sub_self,zero_mul,(H.puiseuxU n).zero,
      (H.puiseuxD n).zero,value_flip] at hj
    rcases hj with h|h
    · exact (h.not_ge ((hw.mono ht' he (left_mem_Icc.mpr hw.radius.le) hr' hz
        (hu' r (right_mem_Icc.mpr hr.1.le))).trans hu.1)).elim
    exact (h.not_ge ((hw.mono ht' he hr' (left_mem_Icc.mpr hw.radius.le)
      (hl' r (right_mem_Icc.mpr hr.1.le)) hz).trans hl.2)).elim
  exact mul_pos (sub_pos.mpr h) hr.1

end ContactSequence

end Study
end System
end STLC3
