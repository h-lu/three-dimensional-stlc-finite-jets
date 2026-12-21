/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowGroups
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
open FlowWord

def span (f : Family B D F i X univ K) (j : Fin n) :=
  along tiny (fun s => f.dur s j)

lemma GroupWord.duration_eq (G : GroupWord f κ N) (V : View H) (x : Fin N) :
    (G.inBox V).duration x = f.span (G.idx x) := by
  rw [FlowWord.duration,G.box_τ]
  rfl

namespace Node
variable {h : f.Node a I} {V : View H} {ν : Power} {w : PlaneWeight}

def Present (h : f.Node a I) (l r : ℕ) (j : Fin n) :=
  h.InWindow l r j ∧ f.Live j

lemma Present.label (hj : h.Present l r j) (hr : r ≤ B) : i j ∈ I := hj.1.mem hr

lemma Present.group (hj : h.Present l r j) (hr : r ≤ B) :
    ∃ g : Fin B, l ≤ g.val ∧ g.val < r ∧ ∃ x : Fin (h.count g), h.index g x = j :=
  hj.1.group hr hj.2

lemma Present.index (x : Fin (h.count g)) (hl : l ≤ g.val) (hr : g.val < r) :
    h.Present l r (h.index g x) := ⟨InWindow.index x hl hr,(h.valid g x).2⟩

lemma current (h : f.Node a I) (g : Fin B) (x : Fin (h.count g)) : i (h.index g x) =
    I.get ((h.group g).l x) := (h.group g).tag x

lemma letter (h : f.Node a I) (g : Fin B) {d : Label m} (hd : d ∈ I) :
    ∃ x : Fin (h.count g), i (h.index g x) = d := by
  obtain ⟨e,he⟩ := List.mem_iff_get.mp hd
  obtain ⟨x,hx⟩ := h.group_surjective g e
  exact ⟨x,(h.current g x).trans ((congrArg I.get hx).trans he)⟩

namespace Weighted
variable (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X)
include W A hc hr

lemma factor_bound (hl : l ≤ g.val) (hg : g.val < r) {d : Label m} (hd : d ∈ I) :
    V.factor w d * h.groupCharge g ≲ₐ w.S := by
  obtain ⟨_,_,hp⟩ := W.group A hc hr hl hg
  obtain ⟨e,rfl⟩ := List.mem_iff_get.mp hd
  exact hp.paid ((h.group g).view_factors V w) e

lemma span_bound (hj : h.Present l r j) : f.span j ≲ₐ V.factor w (i j) := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  obtain ⟨_,_,hp⟩ := W.group A hc hr hl hg
  have he := hp.duration ((h.group g).view_factors V w) x
  rw [GroupWord.duration_eq] at he
  rw [h.current]
  exact he

lemma slot_cost (hj : h.Present l r j) :
    V.factor w (i j) * f.slotCharge j ≲ₐ w.S := by
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group W.bound
  exact ((h.slot_price g x).1.mul_left _).trans (W.factor_bound A hc hr hl hg (hj.label W.bound))

lemma positive_piece (ht : GroupLimit X D B) (hl : l ≤ g.val) (hg : g.val < r) :
    ∃ x : Fin (h.count g), V.factor w (i (h.index g x)) ≲ₐ f.span (h.index g x) ∧
      0 < V.δ w (i (h.index g x)) := by
  obtain ⟨x,hx⟩ := W.large A hc hr ht hl hg
  refine ⟨x,hx,?_⟩
  obtain ⟨_,_,hh⟩ := W.group A hc hr hl hg
  have he := hh.length x
  rw [GroupWord.duration_eq] at he
  by_contra! hn
  rw [View.factor,Nat.eq_zero_of_le_zero hn,pow_zero] at hx
  exact he.not_ge one_ne_zero hx

end Weighted
end Node
end Hierarchy.Family

end STLC3
