/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Intervening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

/-- One variation of (pairvariation), with all its coefficients
allowed to depend on the parameter. -/
structure Switch (α : Type) (n : ℕ) where
  j : Fin n
  k : Fin n
  σ : α → ℝ
  l : α → ℝ
  h : α → ℝ
  lt : j < k


variable {Z : Field} {ι : Type} [LinearOrder ι] {M S : α → ℝ} {a : α}

namespace Switch
variable {A : ι → Switch α n} {p : Switch α n}

def Ordered (A : ι → Switch α n) :=
  ∀ x y, x < y → (A x).k ≤ (A y).j

def arrange (A : ι → Switch α n) (ha : Ordered A) (a : α) : Pairs ι (Fin n) where
  i x := (A x).j
  j x := (A x).k
  σ x := (A x).σ a
  l x := (A x).l a
  h x := (A x).h a
  lt x := (A x).lt
  ordered := ha

def expense (f : Family B D F i X univ K) (s : α → ℝ) (p : Switch α n) (a : α) :=
  f.toll (s a) p.j * |p.l a| + f.toll (s a) p.k * |p.h a|

def diagonal (f : Family B D F i X univ K) (s : α → ℝ) (p : Switch α n) (a : α) :=
  p.l a * p.h a * f.skew (s a) p.j p.k -
    p.σ a * (p.h a * f.intervening (s a) p.j p.k)

lemma diag (ha : Ordered A) (x : ι) (h : f.moving.Regular i X (f.center (s a))) :
    (arrange A ha a).diag (f.extended (s a) h) x = (A x).diagonal f s a := by
  rw [Pairs.diag,f.terminal_cross,f.extended_between]
  rfl

def Aligns (f : Family B D F i X univ K) (s : α → ℝ) (Z : Field) (p : Switch α n)
    (a : α) : Prop :=
  ∀ h : f.moving.Regular i X (f.center (s a)), ∃ c : ℝ,
    (f.extended (s a) h).D ((f.extended (s a) h).variation p.j p.k (p.σ a) (p.l a) (p.h a)) =
      c • f.columnK (f.normalizeMoving Z) (s a) p.j

structure Valid (f : Family B D F i X univ K) (u : Ultrafilter α) (s S : α → ℝ)
    (Z : Field) (p : Switch α n) : Prop where
  live : f.Live p.j ∧ f.Live p.k
  aligned : ∀ᶠ a in u, p.Aligns f s Z a
  bounded : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ a in u,
    |p.l a|+|p.h a| ≤ R ∧ |p.σ a| ≤ R*S a

lemma expense_pos (ht : Tendsto s (u : Filter α) (𝓝[>] 0))
    (p : Switch α n) : ∀ᶠ a in u, 0 ≤ p.expense f s a := by
  filter_upwards [ht.eventually f.toll_pos] with a ha
  exact add_nonneg (mul_nonneg (ha.1 _).le (abs_nonneg _))
    (mul_nonneg (ha.1 _).le (abs_nonneg _))

def Fails (f : Family B D F i X univ K) (u : Ultrafilter α) (s S M : α → ℝ)
    (p : Switch α n) :=
  Tendsto (fun a => p.expense f s a * S a / M a) (u : Filter α) (𝓝 0) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ a in u, p.diagonal f s a / M a < -d

variable [Fintype ι]
omit [LinearOrder ι] in
lemma uniform (h : ∀ x, (A x).Valid f u s S Z) (hs : ∀ᶠ a in u, 1 ≤ S a) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ a in u, ∀ x, |(A x).l a|+|(A x).h a| ≤ R ∧
      |(A x).σ a| ≤ R * S a := by
  choose r hr he using fun x => (h x).bounded
  refine ⟨∑ x, r x,Finset.sum_nonneg fun x _ => hr x,?_⟩
  filter_upwards [eventually_all.mpr he,hs] with a ha hb x
  have hx := Finset.single_le_sum (f := r) (fun y _ => hr y) (Finset.mem_univ x)
  exact ⟨(ha x).1.trans hx,(ha x).2.trans (mul_le_mul_of_nonneg_right hx (by linarith))⟩

end Switch
end Hierarchy.Family
end STLC3
