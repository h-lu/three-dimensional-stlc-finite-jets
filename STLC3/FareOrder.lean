/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowFare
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
variable {h : f.Node a I} {V : View H} {C : Finset Power} {ν : Power}
variable {w : PlaneWeight} {Q : ℝ → State}
variable {t A₀ L : ℕ} {p : Fin B} {d : Label m}

namespace Fare
variable (P : h.Fare V w l r t A₀ p)
include P

lemma bound : r ≤ B := P.last ▸ p.isLt

lemma small (hg : g.val < r) : grain^t * h.groupCharge g ≲ₐ grain^A₀ := by
  have he := P.last
  rcases (show g ≤ p by omega).eq_or_lt with hh|hh
  · rw [hh]; exact P.upper
  exact ((h.earlier_charge hh).weak.mul_left _).trans P.upper

lemma negligible (hg : g < p) : grain^t * h.groupCharge g ≪ₐ grain^A₀ :=
  ((h.earlier_charge hg).mul_left _).trans P.upper

lemma scale (hj : h.Present l r j) : grain^t * f.slotCharge j ≲ₐ grain^A₀ := by
  obtain ⟨g,_,hg,x,rfl⟩ := hj.group P.bound
  exact ((h.slot_price g x).1.mul_left _).trans (P.small hg)

lemma free (hj : h.Present l p.val j) : grain^t * f.slotCharge j ≪ₐ grain^A₀ := by
  obtain ⟨g,_,hg,x,rfl⟩ := hj.group p.isLt.le
  exact ((h.slot_price g x).1.mul_left _).faint (P.negligible (g := g) hg)

lemma factor (hd : d ∈ I) : V.factor w d ≲ₐ grain^t := grain_below (P.least d hd)

lemma actual (hj : h.Present l r j) : V.factor w (i j) * f.slotCharge j ≲ₐ grain^A₀ :=
  ((P.factor (hj.label P.bound)).mul_right _).trans (P.scale hj)

lemma unpriced (hj : h.Present l p.val j) :
    V.factor w (i j) * f.slotCharge j ≪ₐ grain^A₀ :=
  ((P.factor (hj.label p.isLt.le)).mul_right _).faint (P.free hj)

lemma attained : ∃ x : Fin (h.count p),
    grain^A₀ ≲ₐ V.factor w (i (h.index p x)) * f.slotCharge (h.index p x) := by
  obtain ⟨x,hx⟩ := P.hit
  refine ⟨x,?_⟩
  rw [View.factor,hx]
  exact P.lower.trans ((h.slot_price p x).2.mul_left _)

lemma base (A : f.Scene b α μ R k) : grain^t * f.baseCharge ≲ₐ grain^A₀ := by
  obtain ⟨x,_⟩ := P.hit
  exact ((baseCharge_le A.actual (h.index p x)).mul_left _).trans
    (P.scale (Present.index x P.early (P.last.symm ▸ Nat.lt_succ_self _)))

end Fare
end Node
end Hierarchy.Family

end STLC3
