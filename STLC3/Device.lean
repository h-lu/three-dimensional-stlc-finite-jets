/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileTest
public import STLC3.RayTests
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

/-- Coefficients are affine in the norm of the initial state. No
vanishing hypothesis is made here, so this includes recut profiles. -/
structure Device (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] where
  box : Set E
  compact : IsCompact box
  tame : Rel (· ∈ box)
  fixed : E → Coeff ι
  scaled : E → Coeff ι
  regular : ∀ p ∈ box, AnalyticAt ℝ fixed p ∧ AnalyticAt ℝ scaled p
  positive : ∀ p ∈ box, Nonnegative (fixed p) ∧ Nonnegative (scaled p)
  zero : ∃ p ∈ box, fixed p = 0 ∧ scaled p = 0

namespace Device
variable {D : Device E ι} {M : System.Move} {hv : ∀ i, InCube (v i)}

def weight (D : Device E ι) (p : E) (l : ℝ) (x : State) :=
  weights (D.fixed p) (D.scaled p) l x

def run (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) (p : E)
    (l : ℝ) (x : State) := endpoint hv X (D.weight p l x,x)

def relation (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) : System.Move :=
  fun z => ∃ p ∈ D.box, D.run hv X p z.1 z.2.1 = z.2.2

lemma bound (D : Device E ι) : ∃ A : ℝ, 0 < A ∧ ∀ p ∈ D.box, ‖D.fixed p‖ ≤ A ∧
    ‖D.scaled p‖ ≤ A := by
  obtain ⟨B,hB⟩ := D.compact.exists_bound_of_continuousOn
    (f := D.fixed) (fun p hp => (D.regular p hp).1.continuousAt.continuousWithinAt)
  obtain ⟨C,hC⟩ := D.compact.exists_bound_of_continuousOn
    (f := D.scaled) (fun p hp => (D.regular p hp).2.continuousAt.continuousWithinAt)
  exact ⟨max 1 (max B C),by positivity,fun p hp => ⟨le_max_of_le_right
    (le_max_of_le_left (hB p hp)),le_max_of_le_right (le_max_of_le_right (hC p hp))⟩⟩

lemma weight_le (h : ‖D.fixed p‖ ≤ A ∧ ‖D.scaled p‖ ≤ A) (hl : 0 ≤ l) (hx : ‖x‖ ≤ 1) :
    ‖D.weight p l x‖ ≤ l * (2*A) := by
  rw [weight,weights,norm_smul,Real.norm_of_nonneg hl]
  apply mul_le_mul_of_nonneg_left _ hl
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),two_mul]
  exact add_le_add h.1 ((mul_le_of_le_one_left (norm_nonneg _) hx).trans h.2)

lemma weight_lip (h : ‖D.scaled p‖ ≤ A) (hl : 0 ≤ l) (x y : State) :
    ‖D.weight p l x-D.weight p l y‖ ≤ l * (A*‖x-y‖) := by
  rw [weight,weight,weights,weights,← smul_sub,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,norm_smul,Real.norm_of_nonneg hl,Real.norm_eq_abs,mul_comm A]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_norm_sub_norm_le x y) h (norm_nonneg _) (norm_nonneg _)) hl

lemma idle_run (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ x in 𝓝 (0:State), ∀ t, D.relation hv X (t,x,x) := by
  obtain ⟨p,hp,h₁,h₂⟩ := D.zero
  filter_upwards [idle hv X] with x hx t
  refine ⟨p,hp,?_⟩
  simp only [run,weight,weights,h₁,h₂,smul_zero,add_zero,endpoint,hx]
  rfl

lemma small (D : Device E ι) {P : Coeff ι × State → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ z in 𝓝 (0:ℝ × State), ∀ p ∈ D.box, P (D.weight p z.1 z.2,z.2) := by
  apply tube (P := fun z : (ℝ × State) × E => P (D.weight z.2 z.1.1 z.1.2,z.1.2)) D.compact
  intro p hp
  have hf := (D.regular p hp).1.continuousAt
  have hg := (D.regular p hp).2.continuousAt
  have hc : ContinuousAt (fun z : (ℝ × State) × E => (D.weight z.2 z.1.1 z.1.2,z.1.2)) (0,p) :=
    (continuousAt_fst.fst.smul ((hf.comp continuousAt_snd).add
      (continuousAt_fst.snd.norm.smul (hg.comp continuousAt_snd)))).prodMk_nhds continuousAt_fst.snd
  have ht := hc.tendsto
  simp only [Prod.fst_zero,Prod.snd_zero,weight,weights,zero_smul,← Prod.zero_eq_mk] at ht
  exact ht.eventually h

end Device
end Motion
end STLC3
