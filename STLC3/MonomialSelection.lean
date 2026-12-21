/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialTie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P Q : ℝ → State} {e e' : ℕ × ℕ} {E : Set (ℕ × ℕ)}
namespace Stable
variable (S : h.Stable V Ξ l r) (U : h.BetweenPowers V Ξ l r)
include S U


lemma compare_front (hc : tests E ⊆ Ξ) (ha : e ∈ front E) (hb : e' ∈ front E)
    (hne : e ≠ e') :
    (∀ Q, h.Inside l r Q → val e (V.rad Q) (V.width Q) ≪ₐ val e' (V.rad Q) (V.width Q)) ∨
    (∀ Q, h.Inside l r Q → val e' (V.rad Q) (V.width Q) ≪ₐ val e (V.rad Q) (V.width Q)) := by
  rcases opposed ha hb hne with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact S.compare U h₁ h₂ (hc (tie_mem ha hb))
  exact (S.compare U h₁ h₂ (hc (tie_mem hb ha))).symm

theorem monomial (hc : tests E ⊆ Ξ) (he : E.Nonempty) :
    ∃ a ∈ front E, ∀ Q, h.Inside l r Q → Monom.First E a (V.rad Q) (V.width Q) := by
  have hp := S.toWindow.before.inside
  let P := pointTime f (h.markTime l)
  let F₀ := (front_finite E).toFinset
  obtain ⟨b,hb,_⟩ := minimal he.choose_spec
  have hm (x : ℕ × ℕ) : x ∈ F₀ ↔ x ∈ front E := Finite.mem_toFinset _
  obtain ⟨c,hh,ht⟩ := F₀.exists_max_image (fun a => val a (V.rad P) (V.width P)) ⟨b,(hm b).mpr hb⟩
  have hh' := (hm c).mp hh
  refine ⟨c,hh',fun Q hq => first_of_front hh' (V.rad_small hq.limit)
    (V.width_small hq.limit) ?_⟩
  intro d hd hne
  rcases S.compare_front U hc hd hh' hne with hw|hw
  · exact hw _ hq
  have hpos := val_pos d (S.rad_pos hp) (S.width_pos hp)
  exact ((hw _ hp).not_ge hpos.ne' (below hpos.le (ht d ((hm d).mpr hd)))).elim

end Stable
end Node
end Hierarchy.Family

end STLC3
