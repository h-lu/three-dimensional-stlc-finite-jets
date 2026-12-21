/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CorridorLinks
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
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}


/-- Two ordinary connections and a single possibly varying profile.
Each of the three positions allows an empty piece. -/
def Travel (R : Row) (M : Pattern) (S : Set Pair) (η C τ m : ℝ) :=
  ∃ s t : ℝ, ∃ p q : Pair,
    Step R plain S η 1 τ 0 (R.onArc s) p ∧
    Step R M S η C τ m p q ∧
    Step R plain S η 1 τ 0 q (R.onArc t)

/-- A local window claim. The bound on the horizontal coefficient
precedes the tolerance, the neighbourhood and the time budget. -/
def Window (V : Ultrafilter β) (D : β → Row) (M : Pattern) (d : β → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ η δ τ : ℝ, 0 < η → 0 < δ → 0 < τ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in V, Travel (D i) M ((D i).zone δ) η C τ (c*d i)

theorem Core.connect (h : Core V D M d) (hc : Corridor V D) (hd : ∀ᶠ i in V, 0 ≤ d i) :
    Window V D M d := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro η δ τ hη hδ hτ
  obtain ⟨b,hb,hb',he⟩ := hc.links hη hδ hτ
  obtain ⟨c,hc,h⟩ := h η b τ hη hb hτ
  refine ⟨c,hc,?_⟩
  filter_upwards [h,hd,he] with i hi hp he
  obtain ⟨p,q,hp',hq',hm⟩ := hi
  obtain ⟨s,hs⟩ := (he p hm.ends.1 hp').1
  obtain ⟨t,ht⟩ := (he q hm.ends.2 hq').2
  exact ⟨s,t,p,q,hs,hm.mono ((D i).zone_mono hb') le_rfl le_rfl le_rfl
    (mul_nonneg hc.le hp),ht⟩

lemma Travel.weaken {m' C' τ' : ℝ} {S S' : Set Pair} (h : Travel R M S η C τ m)
    (hs : S ⊆ S') (hm : m' ≤ m) (hn : 0 ≤ m') (hC : C ≤ C') (hτ : τ ≤ τ') :
    Travel R M S' η C' τ' m' := by
  obtain ⟨s,t,p,q,h₁,h₂,h₃⟩ := h
  exact ⟨s,t,p,q,h₁.mono hs le_rfl hτ le_rfl le_rfl,h₂.mono hs hC hτ hm hn,
    h₃.mono hs le_rfl hτ le_rfl le_rfl⟩

theorem Joint.windows (J : Joint U V Y) (h : ∀ᶠ i in U, Thin V (sectionAt Y i))
    (hc : ∀ᶠ i in U, Corridor V (rows (sectionAt Y i)))
    (hd : ∀ᶠ i in U, ∀ᶠ r in V, 0 ≤ (Y (i,r)).toRow.centreD) :
    ∃ M : Pattern, ∀ᶠ i in U, Window V (rows (sectionAt Y i)) M
      (Row.centreD ∘ (rows (sectionAt Y i))) := by
  obtain ⟨M,hm⟩ := J.cores h
  refine ⟨M,?_⟩
  filter_upwards [hm,hc,hd] with i hi hc hd
  exact hi.connect hc hd

end Comparison
end STLC3
