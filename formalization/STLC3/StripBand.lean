/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShiftChoice
public import STLC3.StripEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type}

namespace Band
variable {B : Band E κ} {x : E} {C D u : ℝ}

variable {M : Band (ℝ × ℝ) κ}

structure TameStrip (M : Band (ℝ × ℝ) κ) : Prop where
  lo : OnStrip M.lo
  hi : OnStrip M.hi
  rate : ∀ j, OnStrip (M.rate j)
  slope : ∀ j, OnStrip (M.slope j)
  error : ∀ j, OnStrip (M.error j)

theorem TameStrip.uniform [Finite κ] (h : M.TameStrip)
    (hh : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
      M.Admits (fun s => (s,u s))) :
    ∃ (C : ℝ) (g : ℝ × ℝ → ℝ), 1 ≤ C ∧ Func g ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, M.Fits (s,u) C (g (s,u)) := by
  obtain ⟨a,ha,ea⟩ := h.lo
  obtain ⟨b,hb,eb⟩ := h.hi
  choose r hr er using h.rate
  choose t ht et using h.slope
  choose f hf ef using h.error
  let N : Band (ℝ × ℝ) κ := ⟨a,b,r,t,f⟩
  have hn : N.Definable := ⟨ha,hb,hr,ht,hf⟩
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, ∀ C x : ℝ,
      M.Fits (s,u) C x ↔ N.Fits (s,u) C x := by
    filter_upwards [ea.point,eb.point,eventually_all.mpr (fun j => (er j).point),
      eventually_all.mpr (fun j => (et j).point),
      eventually_all.mpr (fun j => (ef j).point)] with s ha' hb' hr' ht' hf' u hu C x
    have h₁ (j) := hr' j u hu
    have h₂ (j) := ht' j u hu
    have h₃ (j) := hf' j u hu
    simp only [N,Fits,ha' u hu,hb' u hu,h₁,h₂,h₃]
  obtain ⟨C,g,hc,hg,_,he⟩ := Band.uniform hn OnStrip.interval (by
    intro u hu hv
    obtain ⟨v,hl,hd⟩ := hh u hu.scalar hv
    refine ⟨v,?_,?_⟩
    · simp only [Function.comp_def] at hl
      rw [along_eq.mpr (ea.selected hv),along_eq.mpr (eb.selected hv)] at hl
      exact hl
    · intro j
      have h₀ := hd j
      simp only [Function.comp_def] at h₀
      rw [along_eq.mpr ((er j).selected hv),along_eq.mpr ((et j).selected hv),
        along_eq.mpr ((ef j).selected hv)] at h₀
      exact h₀)
  exact ⟨C,g,hc,hg,(hs.and he).mono fun _ h₀ u hu =>
    (h₀.1 u hu _ _).mpr (h₀.2 u hu)⟩

end Band
end Transport
end STLC3
