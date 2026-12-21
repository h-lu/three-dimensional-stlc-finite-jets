/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PreparedSlide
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


def rebase (s : ℝ) (p : Pair) : Pair := (s+p.1,p.2)

lemma Row.zone_rebase (hs : |s| + b ≤ δ) (hp : p ∈ (R.slide s).zone b) :
    rebase s p ∈ R.zone δ := by
  have hb := (le_add_of_nonneg_left (abs_nonneg s)).trans hs
  exact ⟨(abs_add_le _ _).trans_lt ((add_lt_add_right hp.1 _).trans_le hs),
    hp.2.trans_le hb⟩

lemma ReferenceAt.rebase {a X : ℝ → ℝ} {κ : ℝ}
    (h : ReferenceAt (R.slide s) η c b κ a X t) :
    ReferenceAt R η c b κ (fun u => s+a u) X t := by
  refine ⟨differentiableAt_const _ |>.add h.time,h.horizontal,h.vertical,?_⟩
  rw [(h.time.hasDerivAt.const_add s).deriv]
  exact h.residual

lemma Step.rebase (h : Step (R.slide s) M ((R.slide s).zone b) η C τ m p q)
    (hs : |s|+b ≤ δ) :
    Step R M (R.zone δ) η C τ m (Comparison.rebase s p) (Comparison.rebase s q) := by
  rcases h with ⟨rfl,hp,hm⟩|⟨u,c,l,f,a,X,k,h⟩
  · exact Or.inl ⟨rfl,Row.zone_rebase hs hp,hm⟩
  exact Or.inr ⟨u,c,l,f,fun t => s+a t,X,k,h.duration,h.scale,h.switch,h.pattern,
    congrArg (Comparison.rebase s) h.start,congrArg (Comparison.rebase s) h.finish,
    fun t ht => Row.zone_rebase hs (h.inside _ ht),h.vertical,h.positive,
    fun t ht => (h.equation _ ht).rebase⟩

lemma Travel.rebase (h : Travel (R.slide s) M ((R.slide s).zone b) η C τ m)
    (hs : |s|+b ≤ δ) : Travel R M (R.zone δ) η C τ m := by
  obtain ⟨u,v,p,q,h₁,h₂,h₃⟩ := h
  exact ⟨s+u,s+v,Comparison.rebase s p,Comparison.rebase s q,
    h₁.rebase hs,h₂.rebase hs,h₃.rebase hs⟩

/-- The spatial restriction can be chosen before any time budget.
This order allows the coefficient bound to depend on that restriction. -/
def Outcome (V : Ultrafilter β) (D : β → Row) (M : Pattern) (d : β → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ η τ : ℝ, 0 < η → 0 < τ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in V, Travel (D i) M ((D i).zone δ) η C τ (c*d i)

lemma Window.outcome (h : Window V D M d) : Outcome V D M d := by
  obtain ⟨C,hC,h⟩ := h
  exact fun δ hδ => ⟨C,hC,fun η τ hη hτ => h η δ τ hη hδ hτ⟩

end Comparison
end STLC3
