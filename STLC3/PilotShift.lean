/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowPilot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {j : Column}
    {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {a b : β × I → ℝ} {p q : β × I → Pair}


def Row.adjusted (D : Row) (t : ℝ) (p : Pair) (e : ℝ) := (D.H t,p.2+e)

def Row.shiftRate (D : Row) (t : ℝ) (p : Pair) (e : ℝ) :=
  D.a t (D.adjusted t p e) - D.a t p

lemma Near.adjusted {e : β × I → ℝ} (h : Near V D a p) (hd : Region V D)
    (he : Pack V e) (hs : Tendsto e (box V I) (𝓝 0)) :
    Near V D a (fun z => (D z.1).adjusted (a z) (p z) (e z)) := by
  have hb := h.point.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨h.time,(pack_comp hd.height h.time h.small).prod (hb.add he),h.small,?_⟩
  have h₂ : Tendsto (fun z => (p z).2 - (D z.1).A (a z)) (box V I) (𝓝 0) :=
    (continuous_snd.tendsto _).comp h.close
  have ht := (tendsto_const_nhds (x := (0:ℝ)) (f := box V I)).prodMk_nhds (h₂.add hs)
  rw [zero_add] at ht
  apply ht.congr'
  exact Eventually.of_forall fun z => by
    ext <;> simp [Row.adjusted,Row.graph]
    ring

lemma Near.shift_rate (h : Near V D a p) (hd : Region V D) {e : β × I → ℝ}
    (he : Pack V e) (hs : Tendsto e (box V I) (𝓝 0)) :
    Pack V (fun z => (D z.1).shiftRate (a z) (p z) (e z)) :=
  ((h.adjusted hd he hs).value hd hd.horizontal).sub (h.value hd hd.horizontal)

structure Correction (V : Ultrafilter β) (D : β → Row) (a : β × ℝ → ℝ)
    (p : β × ℝ → Pair) (e : β × ℝ → ℝ) : Prop where
  packed : Pack V e
  start : ∀ᶠ i in V, e (i,0) = 0
  solves : ∀ᶠ z in box V ℝ,
    HasDerivAt (fun t => e (z.1,t)) ((D z.1).shiftRate (a z) (p z) (e z)) z.2

lemma Pilot.correct {a f : β × ℝ → ℝ} {p : β × ℝ → Pair} (P : Pilot V D a p f) :
    ∃ e, Correction V D a p e := by
  have ht := pack_fst V ℝ ℝ
  have hv := pack_snd V ℝ ℝ
  have hp := P.reparam ht (pack_input ht (Eventually.of_forall fun _ => rfl))
  have hg := hp.shift_rate P.regular hv (pack_input hv (Eventually.of_forall fun _ => rfl))
  obtain ⟨e,he,_,h₀,hd⟩ := pack_solution hg
  exact ⟨e,he,h₀,hd⟩

end Comparison
end STLC3
