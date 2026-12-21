/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PolynomialFamily
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter E}

/-- A filter on which finitely many analytic sign tests can always be
settled simultaneously. It need not be an ultrafilter. -/
def Stable (l : Filter E) : Prop :=
  ∀ f : E → ℝ, AnalyticAt ℝ f 0 → ∃ s, ∀ᶠ x in l, SignType.sign (f x) = s

def Fixed {α β : Type*} (l : Filter α) (f : α → β) := ∃ b, ∀ᶠ x in l, f x = b

namespace Fixed

variable {E : Type*} {l : Filter E} {α β γ : Type*} {f : E → α} {g : E → β}

lemma const (l : Filter E) (a : α) : Fixed l (fun _ => a) :=
  ⟨a,Eventually.of_forall (fun _ => rfl)⟩

lemma congr {f' : E → α} (h : Fixed l f) (he : f =ᶠ[l] f') : Fixed l f' := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,he.symm.trans ha⟩

lemma map (h : Fixed l f) (u : α → β) : Fixed l (fun x => u (f x)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨u a,ha.mono (fun _ he => congrArg u he)⟩

lemma map₂ (hf : Fixed l f) (hg : Fixed l g) (u : α → β → γ) :
    Fixed l (fun x => u (f x) (g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨u a b,(ha.and hb).mono (fun _ he => congrArg₂ u he.1 he.2)⟩

end Fixed

namespace Stable

variable (h : Stable l) {p : E → ℝ[X]} {f : E → ℝ}

include h

lemma decide_zero (hf : AnalyticAt ℝ f 0) :
    (∀ᶠ x in l, f x = 0) ∨ (∀ᶠ x in l, f x ≠ 0) := by
  obtain ⟨s,hs⟩ := h f hf
  by_cases he : s = 0
  · exact Or.inl (hs.mono (fun x hx => sign_eq_zero_iff.mp (hx.trans he)))
  · exact Or.inr (hs.mono (fun x hx => sign_ne_zero.mp (hx.trans_ne he)))

/-- A uniform bound on degree suffices. The actual degree can drop even
at every point of the filter. -/
theorem degree (hp : Family p) : (∀ᶠ x in l, p x = 0) ∨
    ∃ n, ∀ᶠ x in l, p x ≠ 0 ∧ (p x).natDegree = n := by
  obtain ⟨n,hn⟩ := hp.deg
  suffices ∀ n, (∀ᶠ x in l, (p x).natDegree ≤ n) →
      (∀ᶠ x in l, p x = 0) ∨ ∃ d, ∀ᶠ x in l, p x ≠ 0 ∧ (p x).natDegree = d from
    this n (Eventually.of_forall hn)
  clear hn n
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases h.decide_zero (hp.coeff n) with hz|hz
    · cases n with
      | zero =>
        left
        filter_upwards [hn,hz] with x hx he
        have hh := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hx)
        rwa [he,map_zero] at hh
      | succ n =>
        apply ih n (Nat.lt_succ_self n)
        filter_upwards [hn,hz] with x hx he
        by_cases h₀ : p x = 0
        · simp [h₀]
        have hn : (p x).natDegree ≠ n+1 := fun h' => leadingCoeff_ne_zero.mpr h₀
          (by rw [← coeff_natDegree,h',he])
        omega
    · right
      refine ⟨n,?_⟩
      filter_upwards [hn,hz] with x hx he
      exact ⟨fun hh => he (by rw [hh,coeff_zero]),natDegree_eq_of_le_of_coeff_ne_zero hx he⟩

lemma sign_right (hp : Family p) (a : ℝ) : Fixed l (fun x => right a (p x)) := by
  obtain ⟨n,hn⟩ := hp.deg
  induction n generalizing p with
  | zero =>
    have he (x) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hn x))
    obtain ⟨s,hs⟩ := h _ (hp.coeff 0)
    refine ⟨(s:ℝ),?_⟩
    filter_upwards [hs] with x hx
    rw [right,he,signRight_C,hx]
  | succ n ih =>
    have hd := hp.evaluation (analyticAt_const (v := a))
    rcases h.decide_zero hd with hz|hz
    · refine (ih hp.deriv (fun x => (natDegree_derivative_le _).trans
        (Nat.sub_le_iff_le_add.mpr (hn x)))).congr ?_
      filter_upwards [hz] with x hx
      rw [right,right,signRight_of_eval_eq_zero hx]
    · obtain ⟨s,hs⟩ := h _ hd
      refine ⟨(s:ℝ),?_⟩
      filter_upwards [hz,hs] with x hx he
      rw [right_ne hx,sgn,he]

lemma sign_left (hp : Family p) (a : ℝ) : Fixed l (fun x => left a (p x)) :=
  h.sign_right (hp.comp_fixed (-X)) (-a)

end Stable
end Sturm
end STLC3
