/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotAllowance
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

variable {D : ℝ → ℝ}


/-- Hypotheses of the positive limiting velocity case on a single segment. -/
structure Positive (B : Slot) (Y : κ → Field) (d : κ → ℝ → ℝ) (D : ℝ → ℝ) (n : ℕ) : Prop where
  parameters : B.Parameters
  time : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < B.span s
  solves : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ v ∈ Icc (0:ℝ) 1, B.A.Solves B.V (s,v)
  scale : one.known D
  units : ∀ i, one.known (d i)
  analytic : ∀ i, AnalyticAt ℝ (Y i) 0
  bounds : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
    B.Unmarked u (along tiny D)
  letters : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
    ∀ i, (B.atArc u).Letter (B.sample (Y i) (d i) u) ∧
      (B.atArc u).eD (B.sample (Y i) (d i) u) ≲ₐ along tiny D
  levels : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
    ∀ i, ∀ j : Fin n, B.Level u (Y i) (d i) j.val ∧
      (B.atArc u).eD (B.probe (Y i) (d i) (j.val+1) u) ≲ₐ along tiny D

open OnStrip
namespace Positive
variable (h : B.Positive Y d D n)
include h

lemma start : B.Unmarked (fun _ => 0) (along tiny D) :=
  h.bounds _ (one.const _) (Eventually.of_forall fun _ => left_mem_Icc.mpr zero_le_one)

lemma data : B.Data := h.parameters.data h.start.toRegular

theorem uniform [Finite κ] :
    ∃ (C : ℝ) (g : Domain → ℝ), 1 ≤ C ∧ Func g ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, (B.shifts Y d D n).Fits (s,u) C (g (s,u)) :=
  (h.data.shifts h.units h.analytic h.scale n).uniform fun u hu hv =>
    (h.bounds u hu hv).admits h.analytic (h.levels u hu hv)

lemma speed : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, 0 < B.speed (s,u) :=
  h.data.speed.positive fun u hu hv => (h.bounds u hu hv).moving

lemma vertical : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, (B.point (s,u)).z ≠ 0 :=
  h.data.vertical.nonzero fun u hu hv => (h.bounds u hu hv).basis.mono fun _ hh => hh.vertical

lemma independent :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      area B.F (B.point (s,u)).J (B.point (s,u)).E.v ≠ 0 :=
  ((area_func B.F h.data.J).clm h.data.E).nonzero
    fun u hu hv => (h.bounds u hu hv).basis.mono fun _ hh => hh.area_ne

lemma fields (t : ℝ → ℝ) (hw : AnalyticAt ℝ W 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      AnalyticAt ℝ (B.field W t s) ((B.body s).q (s,u)) := by
  have he := tube (P := fun z => AnalyticAt ℝ W (B.A.q z)) isCompact_Icc
    (b := (0:ℝ)) (fun v hv => (h.data.state v hv).continuousAt.tendsto.eventually
      (by rw [h.data.zero v hv]; exact hw.eventually_analyticAt))
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hs v hv =>
    units_analytic _ _ (hs v hv)

lemma all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, B.At (s,u) := by
  filter_upwards [h.time,h.solves,h.vertical,h.independent,h.fields B.r h.data.ref]
    with s ht hs hp hi he u hu
  have hd : B.d s ≠ 0 := by
    intro hz
    change 0 < B.A.τ s/B.d s at ht
    simp [hz] at ht
  have g := (hs u hu).linear (B.L s) hd (B.c s)
  exact ⟨g,g.state,g.dual,he u hu,hp u hu,hi u hu⟩

lemma ceiling : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, B.speed (s,u) ≤ C := by
  obtain ⟨C,hc,he⟩ := h.data.speed.bound (OnStrip.const 1)
    (fun v hv hm => (h.bounds v hv hm).letter.first)
  refine ⟨C,hc,he.mono fun _ hs u hu => (le_abs_self _).trans ?_⟩
  simpa only [abs_one,mul_one] using hs u hu


lemma pay_bound (i : κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      |B.slope (B.pay (Y i) (d i)) (s,u)| ≤ C * |B.allowance (Y i) (d i) D (s,u)| :=
  (h.data.derivative (h.data.pay (h.units i) (h.analytic i))).bound
    (h.data.allowance (h.units i) (h.analytic i) h.scale)
    (fun v hv hm => (h.bounds v hv hm).allowance (h.analytic i)
      (h.letters v hv hm i).1 (h.letters v hv hm i).2)

end Positive
end Slot
end Transport
end STLC3
