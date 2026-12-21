/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.ErrorGrowth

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

variable {v u : β × ℝ → ℝ}

def paramTime (T : β → Track) (z : β × ℝ) := (T z.1).F*z.2

def guide (T : β → Track) (v : β × ℝ → ℝ) (z : β × ℝ) : Pair :=
  (paramTime T z,v z)

def along (T : β → Track) (v : β × ℝ → ℝ) (g : Track → Pair → ℝ) (z : β × ℝ) :=
  g (T z.1) (guide T v z)

lemma Track.diff_deriv (D : Track) (v : ℝ → ℝ) (u : ℝ)
    (hb : DifferentiableAt ℝ D.B (D.F*u)) (hh : DifferentiableAt ℝ D.H (D.F*u))
    (hv : HasDerivAt v (D.rhs (u,v u)) u) :
    HasDerivAt (fun x => D.diff (D.F*x,v x))
      (D.gap*D.adjust (D.F*u,v u) - D.balance (D.F*u)) u := by
  have ht := (hasDerivAt_id' u).const_mul D.F
  have h := ((hb.hasDerivAt.comp u ht).add ((hv.const_add 1).const_mul D.gap)).sub
    (hh.hasDerivAt.comp u ht)
  convert h using 1
  · rfl
  unfold Track.balance Track.rhs Track.scale
  dsimp
  ring

lemma Strip.time_limit (S : Strip V T) :
    Tendsto (fun z => (z.1,paramTime T z)) (box V ℝ) (box V ℝ) :=
  tendsto_fst.prodMk S.F_pack.2

namespace VPath
variable (P : VPath V T v) (S : Strip V T)
include P S

lemma pair : Pack V (guide T v) ∧ Tendsto (guide T v) (box V ℝ) (𝓝 0) :=
  ⟨S.F_pack.1.prod P.packed,S.F_pack.2.prodMk_nhds (pack_input P.packed P.start)⟩

lemma limit :
    Tendsto (fun z => (z.1,guide T v z)) (box V ℝ) (box V Pair) :=
  tendsto_fst.prodMk (P.pair S).2

lemma integrate : ∀ᶠ z in box V ℝ,
    let D := T z.1
    HasDerivAt (fun t => along T v Track.diff (z.1,t))
      (D.gap*D.adjust (guide T v z) - D.balance (paramTime T z)) z.2 := by
  filter_upwards [P.solves,S.time_limit.eventually (pack_analytic S.beta),
    S.time_limit.eventually (pack_analytic S.regular.height)] with z hv hb hh
  exact (T z.1).diff_deriv (fun t => v (z.1,t)) z.2 hb.differentiableAt hh.differentiableAt hv

theorem error :
    Tendsto (fun z => along T v Track.diff z / (T z.1).fee) (box V ℝ) (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := S.auxiliary_bounds
  apply error_limit (q := fun z => (T z.1).gap*(T z.1).adjust (guide T v z) -
    (T z.1).balance (paramTime T z)) hC S.fee
  · filter_upwards [P.start] with i hi
    simp [along,guide,Track.diff,paramTime,hi,Track.lift,Track.gap]
  filter_upwards [P.integrate S,(P.limit S).eventually hc] with z hz he
  exact ⟨hz,he.2⟩

end VPath
end Comparison
end STLC3
