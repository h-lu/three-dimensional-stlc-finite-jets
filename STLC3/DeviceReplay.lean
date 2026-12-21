/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DeviceModel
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

namespace Device
variable {D : Device E ι} {M : System.Move} {hv : ∀ i, InCube (v i)}

open STLC3.System.Cut
variable [FiniteDimensional ℝ E] {μ t δ : ℝ} {K : Kit X Z}

def Flat (D : Device E ι) := ∀ p ∈ D.box, D.scaled p = 0

omit [FiniteDimensional ℝ E] in
lemma run_flat (h : D.Flat) (hp : p ∈ D.box) :
    D.run hv X p t x = endpoint hv X (t • D.fixed p,x) := by
  simp only [run,weight,weights,h p hp,smul_zero,add_zero]

def pack (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) : Pack E where
  box := D.box
  compact := D.compact
  tame := D.tame
  eval := fun z => endpoint hv X (z.1.1 • D.fixed z.1.2,z.2)
  analytic := by
    intro p hp
    let z : (ℝ × E) × State := ((0,p),0)
    have h := ((analytic_fst _).comp (analytic_fst z)).fun_smul
      ((D.regular p hp).1.comp ((analytic_snd _).comp (analytic_fst z)))
    exact (endpoint_analytic hv X).comp_of_eq (h.prod (analytic_snd z))
      (by simp [Prod.zero_eq_mk])
  base := by
    intro p _
    filter_upwards [idle hv X] with x h
    simp only [zero_smul,endpoint,h]
    rfl

omit [FiniteDimensional ℝ E] in
lemma pads (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) : Pads (D.pack hv X) := by
  obtain ⟨p,hp,h₀,_⟩ := D.zero
  filter_upwards [(continuousAt_snd (p := (0:ℝ × State))).tendsto.eventually (idle hv X)]
    with z he _
  refine pass_zero.mpr ⟨p,hp,?_⟩
  change endpoint hv X (z.1 • D.fixed p,z.2) = z.2
  simp only [h₀,smul_zero,endpoint,he]
  rfl

omit [FiniteDimensional ℝ E] in
lemma uses (h : D.Flat) (hd : 0 < δ) (he : (D.relation hv X).LocalEq M δ) :
    (D.pack hv X).Uses M := by
  filter_upwards [closedBall_mem_nhds (0:ℝ × State) hd] with z hz ht p hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_of_nonneg ht] at hz
  exact (he ⟨ht,hz.1⟩ hz.2).mp ⟨p,hp,run_flat h hp⟩

def Ready (D : Device E ι) (hv : ∀ i, InCube (v i)) (K : Kit X Z) (μ : ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ x y : State, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
    D.relation hv X (t,x,y) → D.relation hv X.opposite (t,y,x) →
    SliceMove K.plus K.minus Z μ K.pack t x y

lemma ready (h : D.Flat) (hv : ∀ i, InCube (v i)) (X : System m) (Z : Axis) (μ : ℝ) :
    ∃ K : Kit X Z, D.Ready hv K μ := by
  obtain ⟨U,r,hr,hu,he⟩ := D.valid hv X Z
  obtain ⟨V,s,hs,hv',hf⟩ := D.valid hv X.opposite (-Z)
  let K : Kit X Z := ⟨E,U,V,D.pack hv X,hu,hv',uses h hr he,D.pads hv X⟩
  refine ⟨K,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hs)] with t ht
  refine ⟨_,lt_min hr hs,?_⟩
  intro x y hx hy ha hb
  refine ⟨(he ⟨ht.1.le,ht.2.le.trans (min_le_left _ _)⟩ (hx.trans (min_le_left _ _))).mp ha,
    (hf ⟨ht.1.le,ht.2.le.trans (min_le_right _ _)⟩ (hy.trans (min_le_right _ _))).mp hb,.inl ?_⟩
  obtain ⟨p,hp,hp'⟩ := ha
  exact pass_zero.mpr ⟨p,hp,(run_flat h hp).symm.trans hp'⟩

end Device
end Motion
end STLC3
