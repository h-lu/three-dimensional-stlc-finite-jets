/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotAll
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

open OnStrip

lemma observe_abs (u : ℝ → ℝ) (a : Domain → ℝ) :
    observe u (fun z => |a z|) = |observe u a| := along_abs ..

lemma observe_Z (B : Slot) (u : ℝ → ℝ) (W : Field) (t : ℝ → ℝ) (k : ℕ) :
    observe u (B.Z W t k) =
      (B.atArc u).σ^k*(B.atArc u).val (B.probe W t (k+1) u) := B.Z_along ..

namespace Checked
variable (h : B.Checked Y d n)
include h

lemma bounded (i : κ) (hu : Inside u) : observe u (B.coefficient (Y i) (d i)) ≲ₐ 1 :=
  (h.data.coefficient (h.units i) (h.analytic i)).transfer (OnStrip.const 1)
    (fun v hv hm => (h.letters v hv hm i).1.first) hu

lemma speed_bound (hu : Inside u) : observe u B.speed ≲ₐ 1 :=
  h.data.speed.transfer (OnStrip.const 1) (fun v hv hm => (h.bounds v hv hm).letter.first) hu

lemma ceiling : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, B.speed (s,u) ≤ C := by
  obtain ⟨C,hc,he⟩ := h.data.speed.bound (OnStrip.const 1)
    (fun v hv hm => (h.bounds v hv hm).letter.first)
  refine ⟨C,hc,he.mono fun _ hs u hu => (le_abs_self _).trans ?_⟩
  simpa only [abs_one,mul_one] using hs u hu

lemma relative (hu : Inside u) :
    observe u (B.slope B.speed) ≲ₐ observe u B.speed := by
  apply (h.data.derivative h.data.speed).transfer h.data.speed _ hu
  intro v hv hm
  have g := h.bounds v hv hm
  have he : observe v (B.slope B.speed) =
      (B.atArc v).dotA (B.active v) (B.active v) (B.rate v) :=
    g.toRegular.a_slope B.d g.vel
  rw [he]
  exact g.relative

lemma variation (i : κ) (hu : Inside u) :
    observe u (B.slope (B.coefficient (Y i) (d i))) ≲ₐ
      observe u B.speed + |observe u (B.coefficient (Y i) (d i))| := by
  have hf := h.data.coefficient (h.units i) (h.analytic i)
  rw [← observe_abs]
  apply (h.data.derivative hf).transfer (h.data.speed.add hf.abs) _ hu
  intro v hv hm
  have g := h.bounds v hv hm
  obtain ⟨hl,ha,hc⟩ := h.letters v hv hm i
  unfold observe
  have he := g.toRegular.a_slope (d i) (h.analytic i)
  unfold path at he
  rw [along_add,along_abs,he]
  exact g.variation (h.analytic i) hl ha hc

lemma flow (hu : Inside u) :
    observe u (B.slope B.S) ≲ₐ |observe u B.S| +
      (|observe u (B.Z B.V B.d 1)| + along tiny B.ξ/observe u B.speed +
        |observe u B.P|)/along tiny B.σ := by
  rw [← observe_abs,← observe_abs,← observe_abs]
  have hg := (h.data.Z h.data.d h.data.vel 1).abs
  apply (h.data.derivative h.data.S).transfer (h.data.S.abs.add
    (((hg.add ((OnStrip.parameter h.data.ξ).div h.data.speed)).add h.data.P.abs).div
      (OnStrip.parameter h.data.σ))) _ hu
  intro v hv hm
  have g := h.bounds v hv hm
  unfold observe
  have he := g.S_slope
  have hz := B.Z_one v B.V B.d
  unfold path at he hz
  simp only [along_add,along_div,along_abs,he,hz]
  exact g.flow

end Checked
end Slot
end Transport
end STLC3
