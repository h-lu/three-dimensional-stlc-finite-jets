/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PilotBand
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

variable {D : Row} {M : Pattern} {R : Set Pair} {η δ C τ w c₀ b κ : ℝ}
    {a X k f : ℝ → ℝ} {p q : Pair}


def Row.space (D : Row) (p : Pair) : Pair := (D.H p.1,p.2)
def Row.onArc (D : Row) (t : ℝ) : Pair := (t,D.A t)
def Row.zone (D : Row) (δ : ℝ) : Set Pair := {p | |p.1| < δ ∧ |p.2-D.A p.1| < δ}
def Row.inBand (D : Row) (p : Pair) : Prop := p.2 ∈ D.band p.1

/-- A pointwise version of the reference equation. The vertical
part of the error is absorbed in k. The remaining error is in the
time coordinate only. -/
structure ReferenceAt (D : Row) (η c b κ : ℝ) (a X : ℝ → ℝ) (s : ℝ) : Prop where
  time : DifferentiableAt ℝ a s
  horizontal : HasDerivAt X (D.a (a s) (D.H (a s),X s)*b + c) s
  vertical : HasDerivAt (fun u => D.H (a u)) (D.g (a s) (D.H (a s),X s)*b + κ) s
  residual : |deriv a s - D.f (a s) (D.H (a s),X s)*b| ≤ η*κ

/-- E has a nonnegative scalar times the square profile. W is
either on or off. The variable m is a lower bound on the mass. -/
structure Piece (D : Row) (M : Pattern) (R : Set Pair) (η C τ m : ℝ) (p q : Pair)
    (w c b : ℝ) (f a X k : ℝ → ℝ) : Prop where
  duration : w ∈ Ioc 0 τ
  scale : c ∈ Icc 0 C
  switch : b = 0 ∨ b = 1
  pattern : M.Writes f w
  start : (a 0,X 0) = p
  finish : (a w,X w) = q
  inside : ∀ s ∈ Icc 0 w, (a s,X s) ∈ R
  vertical : ContinuousOn k (Icc 0 w)
  positive : ∀ s ∈ Icc 0 w, 0 ≤ k s ∧ m ≤ w*k s
  equation : ∀ s ∈ Icc 0 w, ReferenceAt D η (c*f s) b (k s) a X s

def Step (D : Row) (M : Pattern) (R : Set Pair) (η C τ m : ℝ) (p q : Pair) :=
  (p = q ∧ p ∈ R ∧ m = 0) ∨ ∃ w c b f a X k, Piece D M R η C τ m p q w c b f a X k

def plain := Pattern.constant 1

lemma plain_writes (w : ℝ) : plain.Writes (fun _ => 1) w := by
  simpa [plain] using Pattern.constant_writes 1 w

lemma Step.mono {R' : Set Pair} {C' τ' m' : ℝ}
    (h : Step D M R η C τ m p q) (hr : R ⊆ R') (hc : C ≤ C') (ht : τ ≤ τ')
    (hm : m' ≤ m) (hm' : 0 ≤ m') : Step D M R' η C' τ' m' p q := by
  rcases h with ⟨h,hp,he⟩|⟨w,c,b,f,a,X,k,h⟩
  · exact Or.inl ⟨h,hr hp,le_antisymm (hm.trans_eq he) hm'⟩
  exact Or.inr ⟨w,c,b,f,a,X,k,{h with
    duration := ⟨h.duration.1,h.duration.2.trans ht⟩
    scale := ⟨h.scale.1,h.scale.2.trans hc⟩
    inside := fun s hs => hr (h.inside s hs)
    positive := fun s hs => ⟨(h.positive s hs).1,hm.trans (h.positive s hs).2⟩}⟩

lemma Step.ends (h : Step D M R η C τ m p q) : p ∈ R ∧ q ∈ R := by
  rcases h with ⟨rfl,hp,_⟩|⟨w,c,b,f,a,X,k,h⟩
  · exact ⟨hp,hp⟩
  rw [← h.start,← h.finish]
  exact ⟨h.inside 0 (left_mem_Icc.mpr h.duration.1.le),h.inside w (right_mem_Icc.mpr h.duration.1.le)⟩

end Comparison
end STLC3
