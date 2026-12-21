/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowDirection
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


structure Stretch (B : Tape ι κ R) (a b : ι) (D : Set κ) (c : κ → R)
    (Q M : ι → R) (n : ℕ) (δ : R) (u p q v : ι) : Prop where
  win : B.Window a b D c Q
  mag : B.Magnitude D c M n
  from_mem : u ∈ Icc a b
  to_mem : v ∈ Icc a b
  le : p ≤ q
  left : B.Retained D Q u p
  right : B.Retained D Q q v
  modest : B.Modest D Q u v
  line : B.Straight D c M Q δ u v

namespace Stretch
variable (S : B.Stretch a b D c Q₀ M₀ n δ u p q v) {i₀ : κ} {j₀ : κ} {w₁ w₂ : ι}
include S

omit [IsStrictOrderedRing R] in
lemma first : u ≤ p := by
  obtain ⟨_,ht,_⟩ := S.left.2.1
  exact ht.1.trans ht.2

omit [IsStrictOrderedRing R] in
lemma last : q ≤ v := by
  obtain ⟨_,ht,_⟩ := S.right.2.1
  exact ht.1.trans ht.2

omit [IsStrictOrderedRing R] in
lemma outer : Icc u v ⊆ Icc a b := Icc_subset_Icc S.from_mem.1 S.to_mem.2

omit [IsStrictOrderedRing R] in
lemma inner : Icc p q ⊆ Icc u v := Icc_subset_Icc S.first S.last

omit [IsStrictOrderedRing R] in
lemma inside : Icc p q ⊆ Icc a b := S.inner.trans S.outer

lemma lower (hx : x ∈ Icc p q) (hd : B.l x ∈ D) : Q₀ x ≤ 10*M₀ x := by
  rcases S.line.1 with h|h
  · exact S.win.lower_rise S.mag S.from_mem S.to_mem S.modest h
      ⟨S.first,S.le.trans S.last⟩ S.left ⟨hx.1,hx.2.trans S.last⟩ hd
  have ht := S.win.lower_fall S.mag S.from_mem S.to_mem S.modest h
    ⟨S.first.trans S.le,S.last⟩ S.right ⟨S.first.trans hx.1,hx.2⟩
  linarith [S.win.inc (S.inside hx) S.to_mem (S.inner hx).2,S.mag.nn x]

lemma posM (hx : x ∈ Icc p q) (hd : B.l x ∈ D) : 0 < M₀ x := by
  linarith [S.lower hx hd,S.win.posQ (S.inside hx)]

lemma longer (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hg : Gap B.l D x y)
    (hn : B.l x ≠ B.l y) :
    ∃ w₁ ∈ Icc u v, ∃ w₂ ∈ Icc u v, w₁ ≤ x ∧ y ≤ w₂ ∧
      B.A x y ≪ₐ B.A w₁ w₂ ∧
      ∀ t ∈ Icc w₁ w₂, Q₀ t ≤ 10*(M₀ x+M₀ y) ∧ M₀ t ≤ 10*(M₀ x+M₀ y) := by
  have hy' := S.inner hy
  have hx' := S.inner hx
  have huv := hx'.1.trans hx'.2
  rcases S.line.1 with h|h
  · have hl := S.lower hy hg.2.2.1
    refine ⟨u,left_mem_Icc.mpr huv,y,hy',hx'.1,le_rfl,
      S.win.light hg (Or.inl hn) (left_mem_Icc.mpr hy'.1)
        ⟨S.first,hy.1⟩ S.left ⟨hx'.1,hg.1.le⟩ (right_mem_Icc.mpr hy'.1),?_⟩
    intro t ht
    have ht' := Icc_subset_Icc (le_refl u) hy'.2 ht
    have hQ := S.win.inc (S.outer ht') (S.inside hy) ht.2
    have hm := h _ ht' _ hy' ht.2
    constructor <;> linarith [S.mag.nn x,S.mag.nn y]
  have hl := S.win.lower_fall S.mag S.from_mem S.to_mem S.modest h
    ⟨S.first.trans S.le,S.last⟩ S.right ⟨hx'.1,hx.2⟩
  refine ⟨x,hx',v,right_mem_Icc.mpr huv,le_rfl,hy'.2,
    S.win.light hg (Or.inl hn) ⟨hx.2,S.last⟩ (right_mem_Icc.mpr hx'.2)
      S.right (left_mem_Icc.mpr hx'.2) ⟨hg.1.le,hy'.2⟩,?_⟩
  intro t ht
  have ht' := Icc_subset_Icc hx'.1 (le_refl v) ht
  have hQ := S.win.inc (S.outer ht') S.to_mem ht.2
  have hm := h _ hx' _ ht' ht.1
  constructor <;> linarith [S.mag.nn x,S.mag.nn y]

lemma across (he : B.VariationEstimate)
    (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hg : Gap B.l D x y) (hn : B.l x ≠ B.l y) :
    M₀ y - M₀ x ≪ₐ M₀ x + M₀ y := by
  obtain ⟨r,hr,t,ht,hrx,hyt,ha,hh⟩ := S.longer hx hy hg hn
  have hr' := S.outer hr
  have ht' := S.outer ht
  have hrt := hrx.trans (hg.1.le.trans hyt)
  let H := M₀ x + M₀ y
  have hp : 0 < H := add_pos_of_pos_of_nonneg (S.posM hx hg.2.1) (S.mag.nn y)
  have h₁ (z) (hz : z ∈ Icc r t) : Q₀ z ≲ₐ H :=
    ⟨10,by
      rw [Nat.cast_ofNat,abs_of_pos hp,abs_of_pos (S.win.posQ (Icc_subset_Icc hr'.1 ht'.2 hz))]
      exact (hh _ hz).1⟩
  have h₂ (z) (hz : z ∈ Icc r t) : M₀ z ≲ₐ H :=
    ⟨10,by
      rw [Nat.cast_ofNat,abs_of_pos hp,abs_of_nonneg (S.mag.nn z)]
      exact (hh _ hz).2⟩
  apply S.mag.diff
  intro j hj
  have hC := S.win.pos j
  have hv := he j r t x y (c j) H hrx hg.1.le hyt hC hp
    ((S.win.reg.submass hr' ht' hrt).faint (S.win.small _ hj)) ha
    ((S.win.mixed hj hr').trans ((h₁ _ (left_mem_Icc.mpr hrt)).mul_left _))
    (fun z hz => (below (abs_nonneg _)
      (S.win.sizeQ (Icc_subset_Icc hr'.1 ht'.2 hz))).trans (h₁ _ hz))
    (fun z hz => (S.win.price (Icc_subset_Icc hr'.1 ht'.2 hz)).trans
      ((h₁ _ hz).mul_left _)) (by
        intro z hz
        have hw := ((via (S.mag.le _ hj z)).trans (h₂ _ hz)).mul_right (c j)
        rw [column,div_mul_cancel₀ _ hC.ne',mul_comm H] at hw
        exact hw)
  rw [mul_comm (c j)] at hv
  simpa only [column,sub_div] using hv.div hC.ne'

end Stretch
end Tape
end IntervalChain
end STLC3
