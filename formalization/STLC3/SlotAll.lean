/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotAdjustment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius Preparation STLC3.Scale
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : ℝ × ℝ → E} {a b : ℝ × ℝ → ℝ}

namespace OnStrip

def observe (u : ℝ → ℝ) (a : ℝ × ℝ → ℝ) := along tiny (fun s => a (s,u s))
def Inside (u : ℝ → ℝ) := ∀ᶠ s in tiny, u s ∈ Icc (0:ℝ) 1

lemma transfer (ha : OnStrip a) (hb : OnStrip b)
    (h : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
      observe u a ≲ₐ observe u b)
    {u : ℝ → ℝ} (hu : Inside u) : observe u a ≲ₐ observe u b := by
  obtain ⟨C,_,he⟩ := ha.bound hb h
  have ht : |observe u a| ≤ Scale.scalar tiny C*|observe u b| := by
    rw [observe,observe,← along_abs,← along_abs,Scale.scalar,← along_mul]
    exact along_le.mpr (((he.filter_mono tiny_le).and hu).mono fun _ hh => hh.1 _ hh.2)
  exact (via ht).trans ((scalar_size tiny C).bounded _ |>.trans (Dominated.abs_left.mpr (same _)))

lemma nonzero (ha : OnStrip a)
    (h : ∀ u, one.known u → (∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) →
      ∀ᶠ s in tiny, a (s,u s) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, a (s,u) ≠ 0 :=
  (ha.abs.positive (fun u hu hv => along_pos.mpr
    ((h u hu hv).mono fun _ hs => abs_pos.mpr hs))).mono fun _ he v hv => abs_pos.mp (he v hv)

end OnStrip
end Tame

namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

namespace Checked
variable (h : B.Checked Y d n)
include h

lemma speed : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, 0 < B.speed (s,u) :=
  h.data.speed.positive fun u hu hv => (h.bounds u hu hv).positive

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

lemma moving (hu : Inside u) : 0 < observe u B.speed :=
  along_pos.mpr (((h.speed.filter_mono tiny_le).and hu).mono fun _ hs => hs.1 _ hs.2)

end Checked
end Slot
end Transport
end STLC3
