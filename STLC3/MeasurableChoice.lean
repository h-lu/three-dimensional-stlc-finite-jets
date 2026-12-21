/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreBoundary
public import STLC3.TameExtrema
public import STLC3.UniformChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ × E → Prop} {R : (ℝ × E) × ℝ → Prop}


/-- A unary tame relation is Borel, since only finitely many points
can belong to it without being interior points. -/
lemma Rel.measurable {p : ℝ → Prop} (h : Rel p) : MeasurableSet {s | p s} := by
  let S := {s | p s}
  obtain ⟨n,hn⟩ := (h.comp (Func.snd (E := ℝ))).uniform_boundary
  have he : (frontier S).Finite := Set.finite_of_encard_le_coe (hn 0)
  have ht : (S \ interior S).Finite := he.subset fun _ hx => ⟨subset_closure hx.1,hx.2⟩
  have eq : S = interior S ∪ (S \ interior S) := by
    exact (union_sdiff_cancel interior_subset).symm
  change MeasurableSet S
  rw [eq]
  exact isOpen_interior.measurableSet.union ht.measurableSet

lemma Func.measurable {f : ℝ → ℝ} (h : Func f) : Measurable f :=
  measurable_of_Ioi fun x => ((Func.const x).lt h).measurable

omit [FiniteDimensional ℝ E] in
theorem Rel.closed_choice {Q : E × ℝ → Prop} (h : Rel Q) :
    ∃ f : E → ℝ, Func f ∧ ∀ x, (∃ t, Q (x,t)) → BddBelow {t | Q (x,t)} →
      IsClosed {t | Q (x,t)} → Q (x,f x) :=
  ⟨_,h.inf,fun _ hn hb hc => hc.csInf_mem hn hb⟩

omit [FiniteDimensional ℝ E] in
theorem Func.measurable_on_curve {f : E → ℝ} {g : ℝ → E} (h : Func f) (hg : Func g) :
    Measurable (fun s => f (g s)) := (h.comp hg).measurable

end Tame
end STLC3
