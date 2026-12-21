/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GapEntry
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


namespace Window
variable (W : B.Window a b D c Q₀) {i₀ : κ}
include W


lemma switch_increase (hy : y ∈ Icc a b) (hs : Switch B.l x y) (hv : v ∈ Icc a b)
    (hyv : y ≤ v) : ∃ e, e ≪ₐ Q₀ v ∧ B.S y ≤ B.S x+e := by
  by_cases h : B.l x ∈ B.marked ∨ B.l y ∈ B.marked
  · exact ⟨0,no_cost _,by simpa using ((W.reg.order _ _ hs).1 h).1.le⟩
  obtain ⟨hh,hh'⟩ := not_or.mp h
  exact ⟨_,(((W.reg.order _ _ hs).2 hh hh').faint (W.xi hy)).trans
    (below (W.posQ hy).le (W.inc hy hv hyv)),by linarith [le_max_left (B.S y-B.S x) 0]⟩

lemma skipgap (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hg : Gap B.l D u v)
    (hn : B.l u ≠ B.l v ∨ (Ioo u v).Nonempty)
    (hm : B.Modest D Q₀ u v) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (he : x ≤ y) :
    ∃ e, e ≪ₐ Q₀ v ∧ B.S y ≤ B.S x + e := by
  have hi := Icc_subset_Icc hx.1 hy.2
  refine W.reg.letters _ _ he (fun r s => ∃ e, e ≪ₐ Q₀ v ∧ B.S s ≤ B.S r + e)
    ?_ ?_ ?_
  · intro r hr s hs hrs h
    rcases hrs.eq_or_lt with h'|h'
    · exact ⟨0,no_cost _,by simp [h']⟩
    have hd := hg.inner hn (hi hr) (hi hs) h' h
    exact ⟨_,W.slow_change hu hv hg hm (hi hr) (hi hs) hrs h hd,by linarith⟩
  · intro r _ s hs h
    exact W.switch_increase (Icc_subset_Icc hu.1 hv.2 (hi hs)) h hv (hi hs).2
  rintro r t s _ _ ⟨e,he,h₁⟩ ⟨f,hf,h₂⟩
  exact ⟨e+f,he.add hf,by linarith⟩

lemma advance (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    Q₀ x ≲ₐ Q₀ y :=
  below (W.posQ hx).le (W.inc hx hy hxy)

/-- Every size inside an interval bounded by large letters has a
large-letter witness, up to an infinitesimal multiple of the final Q. -/
lemma witness (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hu' : B.l u ∈ D) (hv' : B.l v ∈ D)
    (hm : B.Modest D Q₀ u v) (hx : x ∈ Icc u v) :
    ∃ z ∈ Icc u v, B.l z ∈ D ∧ ∃ e, e ≪ₐ Q₀ v ∧ B.size x ≤ B.size z + e := by
  by_cases hn : B.l x ∈ D
  · exact ⟨x,hx,hn,0,no_cost _,by simp⟩
  obtain ⟨p,hp,q,hq,hg,ht⟩ := W.reg.letters.surround hu' hv' hx hn
  have hi := Icc_subset_Icc hu.1 hv.2
  have hs {r s} (hr : r ∈ Icc p q) (ht' : s ∈ Icc p q) := W.skipgap (hi hp) (hi hq) hg (Or.inr ⟨x,ht⟩) (hm.subset hp.1 hq.2) hr ht'
  have hQ := W.advance (hi hq) hv hq.2
  rcases le_total 0 (B.S x) with h|h
  · obtain ⟨e,he,hw⟩ := hs (left_mem_Icc.mpr hg.1.le) (Ioo_subset_Icc_self ht) ht.1.le
    refine ⟨p,hp,hg.2.1,e,he.trans hQ,?_⟩
    unfold size
    rw [abs_of_nonneg h]
    exact hw.trans (add_le_add_left (le_abs_self _) _)
  obtain ⟨e,he,hw⟩ := hs (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hg.1.le) ht.2.le
  refine ⟨q,hq,hg.2.2.1,e,he.trans hQ,?_⟩
  unfold size
  rw [abs_of_nonpos h]
  linarith [neg_le_abs (B.S q)]

lemma projection (hx : x ∈ Icc a b) (hd : B.l x ∈ D) :
    ∃ e, e ≪ₐ Q₀ x ∧ B.size x ≤ |B.Z (B.l x) x / c (B.l x)| + e := by
  have he := (W.seen hx hd).reverse
  exact ⟨_,Faint.abs_left.mpr he,by
    unfold size
    linarith [abs_sub_abs_le_abs_sub (B.S x) (B.Z (B.l x) x / c (B.l x))]⟩

theorem signal (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hu' : B.l u ∈ D) (hv' : B.l v ∈ D)
    (hm : B.Modest D Q₀ u v) (hx : x ∈ Icc u v) :
    ∃ z ∈ Icc u v, B.l z ∈ D ∧
      B.size x ≤ |B.Z (B.l z) z / c (B.l z)| + Q₀ v / 100 := by
  obtain ⟨z,hz,hd,e,he,h⟩ := W.witness hu hv hu' hv' hm hx
  have hw := Icc_subset_Icc hu.1 hv.2 hz
  obtain ⟨f,hf,h₁⟩ := W.projection hw hd
  have ht := (he.add (hf.trans (W.advance hw hv hz.2))).bound 100 (W.posQ hv).le
  norm_num at ht
  exact ⟨z,hz,hd,by linarith [le_abs_self (e+f)]⟩

end Window
end Tape
end IntervalChain
end STLC3
