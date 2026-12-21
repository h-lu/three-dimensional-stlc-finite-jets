/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectInterval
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

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}


def UnitScale (f : ℝ → ℝ) := Tendsto (fun y => f y/y) (𝓝[>] (0:ℝ)) (𝓝 1)

namespace UnitScale

lemma near (h : UnitScale f) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < f y ∧ f y ≤ 2*y ∧ y ≤ 2*f y := by
  filter_upwards [h.eventually_le_const (show (1:ℝ)<2 by norm_num),
    h.eventually_const_le (show (1:ℝ)/2<1 by norm_num),self_mem_nhdsWithin] with y h₁ h₂ hy
  rw [div_le_iff₀ hy] at h₁
  rw [le_div_iff₀ hy] at h₂
  exact ⟨(mul_pos (by norm_num) hy).trans_le h₂,h₁,by linarith only [h₂]⟩

lemma tends (h : UnitScale f) : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,h.near.mono fun _ he => he.1⟩
  apply small_factor (C := 2) _ (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds)
  filter_upwards [h.near] with y he
  rw [abs_of_pos he.1]; exact he.2.1

lemma inverse (h : UnitScale f) (hg : Zoom g) (he : ∀ᶠ y in 𝓝[>] (0:ℝ), f (g y) = y) :
    UnitScale g := by
  have ht := (h.comp hg.tends).inv₀ one_ne_zero
  rw [inv_one] at ht
  apply ht.congr'
  filter_upwards [he] with y he
  simp only [Function.comp_apply,he,inv_div]

lemma pull_flat (h : UnitScale f)
    (hg : Tendsto (fun y => g y/y) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun y => g (f y)/y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (hg.comp h.tends).mul h
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [h.near] with y he
  exact div_mul_div_cancel₀ he.1.ne'

lemma scaled (h : UnitScale f) (β C : ℝ) :
    Tendsto (fun y => C * (f y)^β/y^β) (𝓝[>] (0:ℝ)) (𝓝 C) := by
  have ht := ((Real.continuousAt_rpow_const (1:ℝ) β (Or.inl one_ne_zero)).tendsto.comp
    h).const_mul C
  rw [Real.one_rpow,mul_one] at ht
  apply ht.congr'
  filter_upwards [h.near,self_mem_nhdsWithin] with y he hy
  simp only [Function.comp_apply,Real.div_rpow he.1.le (le_of_lt hy),mul_div_assoc]

lemma narrower (h : UnitScale f) (β : ℝ) (ha : A < u) (hb : v < B') :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ x : ℝ, Inside β u v y x → Inside β A B' (f y) x := by
  filter_upwards [(h.scaled β A).eventually_lt_const ha,
    (h.scaled β B').eventually_const_lt hb,self_mem_nhdsWithin] with y h₁ h₂ hy x hx
  exact ⟨((div_lt_iff₀ (Real.rpow_pos_of_pos hy _)).mp h₁).trans hx.1,
    hx.2.trans ((lt_div_iff₀ (Real.rpow_pos_of_pos hy _)).mp h₂)⟩

end UnitScale

variable {U : ℝ → ℝ → State}

lemma Projects.reparam (h : Projects X P t k (n+1) β A B' U)
    (hp : Thin F α P) (he : UnitScale f) :
    Projects X P t (k+1) n β A B' (fun y => U (f y)) := by
  intro u v hu hv
  obtain ⟨u',hu',ha⟩ := exists_between hu
  obtain ⟨v',hb,hv'⟩ := exists_between hv
  filter_upwards [he.tends.eventually (h u' v' hu' hv'),he.narrower β ha hb,he.near,
    within_power n,he.tends.eventually (within_power k),self_mem_nhdsWithin]
    with y h hy hn hm hk hp' x hx
  obtain ⟨hu,hv⟩ := h x (hy _ hx)
  exact ⟨hp.enlarge hu (hm _ hn.1 hn.2.1),fun q hq => (hk _ hp' hn.2.2).trans (hv q hq)⟩

lemma flat_extend (hg : one.known g) (ht : Tendsto (fun y => g y/y) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ f, Flat f ∧ g =ᶠ[𝓝[>] 0] f := by
  let f := fun y => if y = 0 then 0 else g y
  have he : g =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_right (show 0 < y from hy).ne').symm
  have hh : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hu := ht.mul (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    rw [zero_mul] at hu
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_mul_cancel₀ _ (show 0 < y from hy).ne'
  exact ⟨f,⟨Puiseux.of_known (one.congr hg he) (hh.congr' he) (by simp [f]),
    ht.congr' (he.mono fun _ he => by rw [he])⟩,he⟩


end Cut
end System
end STLC3
