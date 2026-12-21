/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

/-- Two simultaneous tolerances. The first controls F-a'S. The
second compares the selected velocity a' to the original a. -/
def adjustment (B : Slot) : Band Domain Bool where
  lo z := B.speed z/2
  hi z := 2*B.speed z
  rate
    | true => B.Z B.V B.d 0
    | false => B.speed
  slope
    | true => B.S
    | false => fun _ => 1
  error
    | true => fun z => |B.P z|+B.ξ z.1
    | false => fun z => B.span z.1*B.speed z

lemma Data.adjustment (h : B.Data) : B.adjustment.TameStrip := by
  refine ⟨h.speed.div (OnStrip.const _),(OnStrip.const _).mul h.speed,?_,?_,?_⟩
  · rintro (_|_)
    · exact h.speed
    exact h.Z h.d h.vel _
  · rintro (_|_)
    · exact OnStrip.const _
    exact h.S
  · rintro (_|_)
    · exact (OnStrip.parameter h.span).mul h.speed
    exact h.P.abs.add (OnStrip.parameter h.ξ)

lemma Bounds.adjustment (h : B.Bounds u) : B.adjustment.Admits (path u) := by
  refine ⟨(B.moved u).a (B.active u),?_,?_⟩
  · simp only [Function.comp_def,Slot.adjustment,along_div,along_mul,along_num]
    exact h.offset.ratio
  rintro (_|_)
  · simp only [Function.comp_def,Slot.adjustment,along_mul,show along tiny (fun _ => (1:ℝ)) = 1
      from rfl,mul_one]
    rw [Dominated,abs_sub_comm]
    exact h.offset.time h.toRegular.length.weak
  · simp only [Function.comp_def,Slot.adjustment,along_add,along_abs,Z_zero]
    exact h.value

/-- For a fixed finite menu and cutoff, all selections are tested on
the same analytic segment. Only the active letter needs a positive
velocity and the price equality. -/
structure Checked (B : Slot) (Y : κ → Field) (d : κ → ℝ → ℝ) (n : ℕ) : Prop where
  parameters : B.Parameters
  time : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < B.span s
  solves : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ v ∈ Icc (0:ℝ) 1, B.A.Solves B.V (s,v)
  units : ∀ i, one.known (d i)
  analytic : ∀ i, AnalyticAt ℝ (Y i) 0
  bounds : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) → B.Bounds u
  letters : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
    ∀ i, (B.atArc u).Letter (B.sample (Y i) (d i) u) ∧
      (B.atArc u).πK (B.sample (Y i) (d i) u) ≲ₐ 1 ∧
      (B.atArc u).c (B.sample (Y i) (d i) u)*(B.atArc u).πE ≲ₐ 1
  levels : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
    ∀ i, ∀ j : Fin n, B.Level u (Y i) (d i) j.val

namespace Checked
variable (h : B.Checked Y d n)
include h

lemma start : B.Bounds (fun _ => 0) :=
  h.bounds _ (one.const _) (Eventually.of_forall fun _ => left_mem_Icc.mpr zero_le_one)

lemma data : B.Data := h.parameters.data h.start.toRegular

lemma adjust :
    ∃ (C : ℝ) (g : Domain → ℝ), 1 ≤ C ∧ Func g ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, B.adjustment.Fits (s,u) C (g (s,u)) :=
  h.data.adjustment.uniform fun u hu hv => (h.bounds u hu hv).adjustment

theorem uniform [Finite κ] :
    ∃ (C : ℝ) (g : Domain → ℝ), 1 ≤ C ∧ Func g ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, (B.band Y d n).Fits (s,u) C (g (s,u)) :=
  (h.data.band h.units h.analytic n).uniform fun u hu hv =>
    (h.bounds u hu hv).admits h.analytic (h.levels u hu hv)

end Checked
end Slot
end Transport
end STLC3
