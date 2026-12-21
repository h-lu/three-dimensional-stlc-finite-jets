/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DriveRatio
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

variable {rev : Bool} {γ : ℝ}


/-- Length available until the first occurrence of the chosen value,
capped by the size of the coordinate interval. -/
def exitAt (f : ℝ → ℝ) (c b : ℝ) := sInf {x | x = b ∨ x ∈ Icc 0 b ∧ f x = c}

structure ExitAt (f : ℝ → ℝ) (c b u : ℝ) : Prop where
  positive : 0 < u
  bound : u ≤ b
  terminal : u = b ∨ f u = c
  safe : ∀ x ∈ Icc 0 u, c ≤ f x

lemma exit_at {f : ℝ → ℝ} (hb : 0 < b) (hc : c < f 0)
    (hf : ContinuousOn f (Icc 0 b)) : ExitAt f c b (exitAt f c b) := by
  let S := {x : ℝ | x = b ∨ x ∈ Icc 0 b ∧ f x = c}
  have hs : IsCompact S := (isCompact_singleton (x := b)).union
    (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hf continuousOn_const)
      fun _ hx => hx.1)
  obtain ⟨u,hu⟩ := hs.exists_isLeast ⟨b,.inl rfl⟩
  rw [exitAt,show sInf {x | x = b ∨ x ∈ Icc 0 b ∧ f x = c} = u from hu.csInf_eq]
  have he : u = b ∨ u ∈ Icc 0 b ∧ f u = c := hu.1
  have h₁ : u ≤ b := hu.2 (.inl rfl)
  refine ⟨?_,h₁,he.imp_right And.right,?_⟩
  · rcases he with rfl|⟨hu,h⟩
    · exact hb
    exact hu.1.lt_of_ne (fun e => hc.ne (h.symm.trans (congrArg f e.symm)))
  intro x hx
  by_contra! h
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1
    (hf.mono (Icc_subset_Icc_right (hx.2.trans h₁)))
    (show c ∈ Icc (f x) (f 0) from ⟨h.le,hc.le⟩)
  have hh : u ≤ y := hu.2 (.inr ⟨⟨hy.1,hy.2.trans (hx.2.trans h₁)⟩,he⟩)
  exact h.ne ((congrArg f (le_antisymm (hx.2.trans hh) hy.2)).trans he)

lemma exitAt_tame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {a : E → ℝ} (hF : Func F) (ha : Func a) (b : ℝ) :
    Func (fun x => exitAt (fun t => F (x,t)) (a x) b) := by
  apply Rel.inf (P := fun z : E × ℝ => z.2 = b ∨ z.2 ∈ Icc 0 b ∧ F z = a z.1)
  exact (Func.snd.eq (Func.const b)).or
    ((((Func.const 0).le Func.snd).and (Func.snd.le (Func.const b))).and
      (hF.eq (ha.comp Func.fst)))

end Comparison
end STLC3
