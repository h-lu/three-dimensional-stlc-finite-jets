/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RowCruise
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

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q y : Pair} {r₀ : ℝ → Pair}


theorem Region.cruise (h : Region V D) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in V, ∀ p : Pair, ‖p‖ < ρ →
      ∃ q, Cruise (D i) p ρ δ q := by
  obtain ⟨r,_,ht,hs,hv⟩ := pack_flow h.dynamics.1
  have h₀ : Tendsto (fun z => (z.1,r z)) (box V (ℝ × Pair)) (box V Pair) :=
    tendsto_fst.prodMk ht
  have h₁ := (first_limit V).comp h₀
  have h₂ := ht.norm.eventually_lt_const (by simpa using hδ : ‖(0:Pair)‖ < δ)
  obtain ⟨u,hu,hh⟩ := box_bound (hv.and (h₂.and ((h₁.eventually (pack_analytic h.height)).and
    ((h₁.eventually (pack_analytic h.position)).and (h₀.eventually (pack_analytic h.dynamics.2))))))
  obtain ⟨v,hv,he⟩ := box_bound hs
  refine ⟨min u v,lt_min hu hv,?_⟩
  filter_upwards [hh,he] with i hi hi' p hp
  have h (s : ℝ) (hs : |s| < min u v) := hi (s,p) (by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (lt_min_iff.mp hs).1 (lt_min_iff.mp hp).1)
  exact ⟨fun t => r (i,t,p),hi' _ (lt_min_iff.mp hp).2,fun s hs => (h s hs).2.1,
    fun s hs => (h s hs).1,fun s hs => (h s hs).2.2.1.differentiableAt,
    fun s hs => (h s hs).2.2.2.1.differentiableAt,fun s hs => (h s hs).2.2.2.2.continuousAt⟩

namespace Cruise
variable (h : Cruise R p ρ δ r₀)
include h

lemma time (ht : |t| < ρ) :
    HasDerivAt (fun u => (r₀ u).1) (R.speed (r₀ t)) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (h.velocity _ ht)

lemma shift (ht : |t| < ρ) :
    HasDerivAt (fun u => (r₀ u).2) (-R.driveAt (r₀ t)) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (h.velocity _ ht)

lemma horizontal (ht : |t| < ρ) :
    HasDerivAt (fun u => (R.place (r₀ u)).2)
      (R.a (r₀ t).1 (R.atOffset (r₀ t))) t := by
  have hh := (((h.position _ ht).hasDerivAt.comp t (h.time ht)).add (h.shift ht))
  simp only [Row.driveAt,Row.drive,Row.speed,Row.atOffset,Row.space,Row.place,
    neg_sub,add_sub_cancel] at hh
  exact hh

lemma vertical (ht : |t| < ρ) :
    HasDerivAt (fun u => R.H (r₀ u).1)
      (R.g (r₀ t).1 (R.atOffset (r₀ t)) + R.marginAt (r₀ t)) t := by
  simp only [Row.atOffset,Row.space,Row.place,Row.marginAt,Row.margin,add_sub_cancel]
  exact (h.height _ ht).hasDerivAt.comp t (h.time ht)

end Cruise
end Comparison
end STLC3
