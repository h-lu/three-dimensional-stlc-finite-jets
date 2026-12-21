/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroInward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation Scale
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {f : Family B D F i X univ K} {j k l : Fin n}
    {Z : Field} {ι : Type} [LinearOrder ι] {S : ℝ → ℝ} {r : Fin n}

namespace Switch
variable {A : ι → Switch ℝ n}

theorem scaled_cost [Fintype ι] (hr : f.Realizes P Q b c) (hlaw : f.PriceLaw)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (hS : 1 ≤ along tiny S)
    (ha : Ordered A) (h : ∀ x, (A x).Valid f tiny id S Z)
    (he : ∀ x, (A x).cost f ≲ₐ along tiny (f.common r))
    (hs : ∀ x, (A x).AtPrice f r)
    (hw : ∀ x, 1 ≲ₐ along tiny (A x).l)
    (hd : ∀ x, (A x).gain f ≲ₐ along tiny (f.common r)*along tiny S)
    (ht : ∀ x, along tiny S*f.span (A x).j ≪ₐ 1) :
    Fintype.card ι ≤ 20 := by
  have hm := along_pos.mpr ((f.common_pos r).filter_mono tiny_le)
  have hsg : ∀ᶠ a in tiny, 1 ≤ S a := along_le.mp hS
  obtain ⟨R,hR,hu⟩ := uniform h hsg
  obtain ⟨M,hM,hk⟩ := loss_upper hm he
  have hp : 0 < along tiny (fun s => f.common r s * S s) := by
    rw [along_mul]
    exact mul_pos hm (zero_lt_one.trans_le hS)
  obtain ⟨q,_,hq⟩ := list_upper hp (x := fun x => (A x).diagonal f id)
    (fun x => by
      rw [along_mul]
      exact lost (fun hh => hh.2.not_ge hh.1.ne' (hd x)))
  obtain ⟨d,hD,hl⟩ := list_lower hw
  obtain ⟨δ,hδ,hc⟩ := hr.strict_count (f.movingImage_normalized hz hn) hlaw r hD hR M q
  have hdur : ∀ᶠ a in tiny, ∀ x, S a * f.dur a (A x).j < δ :=
    eventually_all.mpr fun x =>
      (eventually_small (x := fun a => S a * f.dur a (A x).j)
        (by rw [along_mul]; exact ht x) hδ).mono fun _ hh => (le_abs_self _).trans_lt hh
  have hv := eventually_all.mpr fun x => (h x).aligned
  obtain ⟨a,⟨hg,hg'⟩,hu,hk,hq,hv,hp,hl,hdur,hS⟩ := ((hc.filter_mono tiny_le).and
    (hu.and (hk.and (hq.and (hv.and ((along_pos.mp hm).and (hl.and (hdur.and hsg)))))))).exists
  let W := arrange A ha a
  have hW : W.Coefficients (f.toll a) R (S a) (M*f.common r a) :=
    ⟨hS,mul_nonneg hM hp.le,fun x => (hu x).1,fun x => (hu x).2,hk⟩
  have ho : f.OnColumn (f.normalizeMoving Z) a hg.regular W := fun x => hv x hg.regular
  have hh : f.Used W := fun x => (h x).live
  rw [← Finset.card_univ]
  refine hg' W _ hW hh ho (fun x => (A x).j) Finset.univ fun x _ =>
    ⟨.inl rfl,?_,(hs x).1,hdur x,?_⟩
  · rw [show W.localCoeff x (A x).j = _ from side_eq ha (.inl rfl) a,side,ite_eq_left rfl]
    exact hl x
  rw [mul_assoc]
  exact (diag (s := id) (a := a) ha x hg.regular).trans_le (hq x)

end Switch
end Hierarchy.Family

end STLC3
