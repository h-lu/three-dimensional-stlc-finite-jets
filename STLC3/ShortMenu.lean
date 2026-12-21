/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileLifted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

variable {R R' : Move} {Z : Axis} {μ δ δ' : ℝ} {ι : Type} {V : Ultrafilter ι} {D : Duo X}
    {J : ι → Space → State} {W : ι → Row} {scale height d : ι → ℝ}
    {Q : ι → ℝ → State}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Field E}

lemma Short.mono (h : Short V R e Q d) (hh : ∀ z, R z → R' z) :
    Short V R' e Q d := by
  intro ε δ hε hδ
  filter_upwards [h ε δ hε hδ] with t ht
  obtain ⟨c,hc,he⟩ := ht
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨s,t,hs,ht,hh'⟩ := hi
  exact ⟨s,t,hs,ht,hh'.mono (Move.many_mono hh _) le_rfl le_rfl⟩

def Offers (D : Duo X) (G : Field E) (R : Move) :=
  ∀ {A : Trial E} {d : ℝ → ℝ} {J : ℝ → Space → State} {e : State}
    {scale height : ℝ → ℝ}, Valid tiny (A.row G) d →
    Duo.Embeds tiny D J (A.row G) e scale height →
    Short tiny R e (fun i => Duo.arc (J i) (A.row G i)) (fun i => height i*d i)

lemma Offers.mono (h : Offers D G R) (hh : ∀ z, R z → R' z) :
    Offers D G R' := fun hv hJ => (h hv hJ).mono hh

/-- A single finite list works for every admissible rescaling
of every comparison graph for the indicated field family. -/
theorem Field.menu (D : Duo X) (G : Field E) (Z : Axis) (μ : ℝ) :
    ∃ R, Pieces X Z μ R ∧ Offers D G R := by
  obtain ⟨S,hp,hS⟩ := G.window
  obtain ⟨R,hR,hm⟩ := Pieces.pool (fun i : ↥S => D.test i.val)
    (fun i => D.menu _ Z μ)
  refine ⟨R,hR,?_⟩
  intro A d J e scale height hv he
  obtain ⟨M,hM,h⟩ := hS A d hv
  exact he.lift (hm ⟨plain,hp⟩) (hm ⟨M,hM⟩) h

end Comparison
end STLC3
