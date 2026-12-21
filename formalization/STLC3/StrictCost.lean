/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeakCost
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

open Scale
variable {Z : Field} {ι : Type} [LinearOrder ι] {M : ℝ → ℝ} {r : Fin n}

namespace Switch
variable {A : ι → Switch ℝ n} {p : Switch ℝ n}


def side (p : Switch ℝ n) (j : Fin n) := if j = p.j then p.l else p.h

lemma side_eq (ha : Ordered A) {x : ι} (hx : j = (A x).j ∨ j = (A x).k) (t : ℝ) :
    (arrange A ha t).localCoeff x j = (A x).side j t := by
  rcases hx with rfl|rfl <;>
    simp [Pairs.localCoeff,arrange,unit_apply,side,(A x).lt.ne,(A x).lt.ne']

lemma Heavy.pick (h : p.Heavy) :
    ∃ j, (j = p.j ∨ j = p.k) ∧ 1 ≲ₐ along tiny (p.side j) := by
  rcases h with h|h
  · exact ⟨p.j,.inl rfl,by simpa [side]⟩
  exact ⟨p.k,.inr rfl,by simpa [side,p.lt.ne']⟩

lemma AtPrice.side (h : p.AtPrice f r) (hx : j = p.j ∨ j = p.k) :
    ∀ z, f.scale z j = f.scale z r := by
  rcases hx with rfl|rfl
  · exact h.1
  exact h.2

theorem strict_cost [Fintype ι] (hr : f.Realizes P Q b c) (hlaw : f.PriceLaw)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (ha : Ordered A) (h : ∀ x, (A x).Valid f tiny id (fun _ => 1) Z)
    (he : ∀ x, (A x).cost f ≲ₐ along tiny (f.common r))
    (hs : ∀ x, (A x).AtPrice f r) (hw : ∀ x, (A x).Heavy)
    (hd : ∀ x, ¬ (0 < (A x).gain f ∧ along tiny (f.common r) ≪ₐ (A x).gain f)) :
    Fintype.card ι ≤ 20 := by
  have hm := along_pos.mpr ((f.common_pos r).filter_mono tiny_le)
  obtain ⟨R,hR,hu⟩ := uniform h (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨M,hM,hk⟩ := loss_upper hm he
  obtain ⟨q,_,hq⟩ := list_upper hm (x := fun x => (A x).diagonal f id)
    (fun x => lost (hd x))
  choose j hj ht using fun x => (hw x).pick
  obtain ⟨d,hD,ht⟩ := list_lower ht
  obtain ⟨δ,hδ,hc⟩ := hr.strict_count (f.movingImage_normalized hz hn) hlaw r hD hR M q
  have hdur : ∀ᶠ s in tiny, ∀ k, f.dur s k < δ := by
    have hu := f.dur_analytic.continuousAt.tendsto.comp tiny_limit
    rw [f.dur_zero] at hu
    exact eventually_all.mpr fun k => (tendsto_pi_nhds.mp hu k).eventually_lt_const hδ
  have hv := eventually_all.mpr fun x => (h x).aligned
  obtain ⟨a,⟨hg,hg'⟩,hu,hk,hq,hv,hp,ht,hdur⟩ := ((hc.filter_mono tiny_le).and
    (hu.and (hk.and (hq.and (hv.and ((along_pos.mp hm).and (ht.and hdur))))))).exists
  let W := arrange A ha a
  have hW : W.Coefficients (f.toll a) R 1 (M*f.common r a) :=
    ⟨le_rfl,mul_nonneg hM hp.le,fun x => (hu x).1,fun x => (hu x).2,hk⟩
  have ho : f.OnColumn (f.normalizeMoving Z) a hg.regular W := fun x => hv x hg.regular
  have hh : f.Used W := fun x => (h x).live
  rw [← Finset.card_univ]
  refine hg' W _ hW hh ho j Finset.univ fun x _ =>
    ⟨hj x,?_,(hs x).side (hj x),by rw [one_mul]; exact hdur _,?_⟩
  · rw [show W.localCoeff x (j x) = _ from side_eq ha (hj x) a]
    exact ht x
  rw [mul_one]
  exact (diag (s := id) (a := a) ha x hg.regular).trans_le (hq x)

end Switch
end Hierarchy.Family
end STLC3
