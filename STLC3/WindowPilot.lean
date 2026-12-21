/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TraceProfile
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


lemma Near.reparam {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {k : β × J → I}
    (h : Near V D a p) (hk : Pack V k) (ht : Tendsto k (box V J) (𝓝 0)) :
    Near V D (fun z => a (z.1,k z)) (fun z => p (z.1,k z)) := by
  have hl : Tendsto (fun z => (z.1,k z)) (box V J) (box V I) := tendsto_fst.prodMk ht
  exact ⟨pack_comp h.time hk ht,pack_comp h.point hk ht,h.small.comp hl,h.close.comp hl⟩

/-- Pilot motion before correcting the horizontal component. p gives
the auxiliary height and critical position. The coefficient is written
as the centre scale times a normalized function. -/
structure Pilot (V : Ultrafilter β) (D : β → Row) (a : β × ℝ → ℝ)
    (p : β × ℝ → Pair) (f : β × ℝ → ℝ) : Prop extends Near V D a p where
  regular : Region V D
  fee : ∀ᶠ i in V, 0 < (D i).fee
  band : ∀ᶠ z in box V ℝ, Band (D z.1) (a z)
  safe : ∀ᶠ z in box V ℝ, (p z).2 ∈ (D z.1).band (a z) ∧
    7/8*(D z.1).fee < (D z.1).margin (a z) (p z).2
  height : Tendsto (fun z => ((p z).1-(D z.1).H (a z)) / (D z.1).fee) (box V ℝ) (𝓝 0)
  clock : ∀ᶠ z in box V ℝ, HasDerivAt (fun t => a (z.1,t)) ((D z.1).f (a z) (p z)) z.2
  horizontal : ∀ᶠ z in box V ℝ, HasDerivAt (fun t => (p (z.1,t)).2)
    ((D z.1).a (a z) (p z) + (D z.1).L 0 * f z) z.2

def pilot (T : β → Track) (v u : β × ℝ → ℝ) (z : β × ℝ) :=
  (T z.1).point (guide T v (z.1,u z))

theorem Tracing.pilot_path {v u : β × ℝ → ℝ} (P : Tracing V T v u) (S : Thin V T) :
    Pilot V (rows T) (follow (paramTime T) u) (pilot T v u) (profile T v u) := by
  have hh := P.pair S.toStrip
  have hg := S.near.reparam hh.1 hh.2
  exact ⟨hg.reparam P.time (pack_input P.time P.initial),S.regular,S.fee,
    P.limit.eventually (S.time_limit.eventually S.band),P.limit.eventually (P.good S.toStrip),
    (P.error S.toStrip).comp P.limit,P.time_eq S,P.position_eq S⟩

end Comparison
end STLC3
