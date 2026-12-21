/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GapCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}

variable {κ : Type} {l : ι → κ} {D : Set κ} {x y z a b : ι}


variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w₀ : κ → R} {δ : R} {E : κ}

open Scale
variable {K L M H J : R} {Q₀ : ι → R} {c : κ → R} {p q : ι} {r t : R}

namespace Tape
variable {B : Tape ι κ R}


variable {M₀ : ι → R}



omit [IsStrictOrderedRing R] in
lemma Straight.restrict {x' y' : ι}
    (h : B.Straight D c M₀ Q₀ δ x y) (hx : x ≤ x') (hy : y' ≤ y) :
    B.Straight D c M₀ Q₀ δ x' y' := by
  have hi := Icc_subset_Icc hx hy
  exact ⟨h.1.imp (fun g _ hr _ ht => g _ (hi hr) _ (hi ht))
    (fun g _ hr _ ht => g _ (hi hr) _ (hi ht)),fun _ hr _ ht => h.2 _ (hi hr) _ (hi ht)⟩

lemma Window.three [Fintype κ] (W : B.Window a b D c Q₀)
    (he : B.VariationEstimate) (G : B.Magnitude D c M₀ (Fintype.card κ))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hm : B.Modest D Q₀ u v)
    (hl : B.Straight D c M₀ Q₀ (tolerance R (Fintype.card κ)) u v)
    (hb : Blocks (Icc u v) 3 (B.Retained D Q₀)) : False := by
  obtain ⟨Y,hy,hy'⟩ := hb
  have h₀ : 0 < 3 := by decide
  have h₁ : 1 < 3 := by decide
  have h₂ : 2 < 3 := by decide
  have hL := Y.gap 0 1 (by decide) h₁
  have hR := Y.gap 1 2 (by decide) h₂
  have hxy := hL.trans ((Y.le _ h₁).trans hR)
  have hi := Icc_subset_Icc hu.1 hv.2
  have hs : B.Stretch a b D c Q₀ M₀ (Fintype.card κ) (tolerance R (Fintype.card κ))
      (Y.a 0) (Y.b 0) (Y.a 2) (Y.b 2) :=
    ⟨W,G,hi (hy _ h₀).1,hi (hy _ h₂).2,hxy,hy' _ h₀,hy' _ h₂,
      hm.subset (hy _ h₀).1.1 (hy _ h₂).2.2,hl.restrict (hy _ h₀).1.1 (hy _ h₂).2.2⟩
  exact hs.conflict rfl rfl he ((contains_extensions B.l B.E).2 _ _ _ _
    (hy' _ h₀).1.2.1 (hy' _ h₂).1.1 hL hR (hy' _ h₁).1)

/-- The four consequences of the two integrated estimates are kept
separate from the combinatorial bound. -/
structure Estimates [Fintype κ] (B : Tape ι κ R) (n m : ℕ) : Prop where
  regular : B.Regular
  ends : B.EndpointEstimate
  sides : B.SideEstimate n
  variation : B.VariationEstimate
  vector : B.VectorEstimate m

def needed (k n m : ℕ) := (n^k*(m*3+2)+1)^(2^k)

theorem Estimates.record_limit [Fintype κ] (h : B.Estimates n m)
    (hn : 0 < n) :
    ¬ Blocks (Icc u v) (needed (Fintype.card κ) n m) (Record B.block B.size u) := by
  intro hB
  obtain ⟨a,b,D,c,Q,W,hh⟩ := h.regular.select hB
  obtain ⟨x,hx,y,hy,_,he,ht⟩ := W.modest h.ends hn h.sides hh
  obtain ⟨M,G,hg⟩ := h.vector a b D c Q W
  have hi := Icc_subset_Icc hx.1 hy.2
  obtain ⟨r,hr,t,ht,_,hs,hb⟩ := ht.hit (by decide : 0 < 3) (hg.restrict hi)
  exact W.three h.variation G (hi hr) (hi ht) (he.subset hr.1 ht.2) hs hb

end Tape
end IntervalChain
end STLC3
