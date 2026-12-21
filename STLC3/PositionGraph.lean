/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Position
open Tame Tame.Radius Singular RayHeight
variable {l u a b x y z t v w C M : ℝ} {f g h : ℝ → ℝ}

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

variable {α β : ℝ → ℝ}

def Valid (k : Kernel) (L U : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  χ p ∈ Icc (L p.1) (U p.1) ∧ deriv (row k p.1 p.2) (χ p) = 0

def Smooth (k : Kernel) (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  DifferentiableAt ℝ (fun z => χ (p.1,z)) p.2 ∧
  DifferentiableAt ℝ (value k p.1 (fun z => χ (p.1,z))) p.2

/-- A path in the horizontal coordinate parametrised by normalized height.
The critical-value estimate is only needed for nonconstant paths. -/
structure Graph (k : Kernel) (t l u C a b : ℝ) (f : ℝ → ℝ) : Prop where
  width : a < b
  domain : Icc a b ⊆ Icc (-C) C
  map : ∀ v ∈ Icc a b, f v ∈ Icc l u
  continuous : ContinuousOn f (Icc a b)
  critical : (∀ v ∈ Ioo a b, deriv (row k t v) (f v) = 0) ∨ ∀ v w, f v = f w
  lip : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, |value k t f v-value k t f w| ≤ |v-w|/10

lemma Range.fixed (R : Range k t l u C M) (hx : x ∈ Icc l u) :
    Graph k t l u C (-C) C (fun _ => x) where
  width := by linarith [R.strip,R.pos]
  domain := Subset.rfl
  map := fun _ _ => hx
  continuous := continuousOn_const
  critical := Or.inr fun _ _ => rfl
  lip := fun v hv w hw => R.lip v hv w hw x hx

lemma Range.branch (R : Range k t (L t) (U t) C M) (hχ : Func χ)
    (ha : Func α) (hb : Func β) (hab : α t < β t)
    (hs : Icc (α t) (β t) ⊆ Icc (-C) C)
    (hp : ∀ z ∈ Ioo (α t) (β t), Valid k L U χ (t,z) ∧ Smooth k χ (t,z)) :
    Graph k t (L t) (U t) C (α t) (β t) (fun v => fill χ α β (t,v)) := by
  have hm := fun z hz => (hp z hz).1.1
  obtain ⟨hm',hc⟩ := close_interval (l := L t) (u := U t) hχ ha hb hab hm
    (fun z hz => (hp z hz).2.1.continuousAt)
  refine ⟨hab,hs,hm',hc,Or.inl ?_,?_⟩
  · intro v hv
    rw [fill_open χ hv]
    exact (hp v hv).1.2
  have hd := R.value_continuous hs hm' hc
  have hu (v) (hv : v ∈ Ioo (α t) (β t)) :
      DifferentiableAt ℝ (value k t (fun z => fill χ α β (t,z))) v ∧
        |deriv (value k t (fun z => fill χ α β (t,z))) v| ≤ 1/10 := by
    have he : value k t (fun z => fill χ α β (t,z)) =ᶠ[𝓝 v] value k t (fun z => χ (t,z)) :=
      (fill_local χ hv).mono fun z h => congrArg (row k t z) h
    obtain ⟨h₀,h₁,h₂⟩ := hp v hv
    refine ⟨he.differentiableAt_iff.mpr h₂,?_⟩
    rw [he.deriv_eq]
    apply R.critical_bound (hs (Ioo_subset_Icc_self hv)) h₁ h₂ _ h₀.2
    filter_upwards [isOpen_Ioo.mem_nhds hv] with z hz
    exact ⟨hs (Ioo_subset_Icc_self hz),hm z hz⟩
  exact fun _ hv _ hw => uniform_lip hd hu hv hw

end Position
end STLC3
