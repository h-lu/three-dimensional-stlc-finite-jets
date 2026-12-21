/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Switch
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

variable {Z : Field} {ι : Type} [LinearOrder ι] {M S : α → ℝ} {a : α}

namespace Switch
variable {A : ι → Switch α n} {p : Switch α n}

variable [Fintype ι]
omit [LinearOrder ι] in
lemma dominated (hm : ∀ᶠ a in u, 0 < M a) (hbad : ∀ x, (A x).Fails f u s S M)
    (C : ℝ) :
    ∀ᶠ a in u, ∀ x, (A x).diagonal f s a < -(C*(∑ y, (A y).expense f s a)*S a) := by
  have he : Tendsto (fun a => C*(∑ y, (A y).expense f s a)*S a / M a)
      (u : Filter α) (𝓝 0) := by
    simpa only [Finset.mul_sum,Finset.sum_mul,Finset.sum_div,mul_div_assoc,mul_assoc,
      Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum Finset.univ (fun x _ => (hbad x).1)).const_mul C
  refine eventually_all.mpr fun x => ?_
  obtain ⟨d,hd,hx⟩ := (hbad x).2
  filter_upwards [hm,hx,he.eventually_lt_const hd] with a ha hb hc
  apply (div_lt_div_iff_of_pos_right ha).mp
  rw [neg_div]
  exact hb.trans (neg_lt_neg hc)

theorem weak (hr : f.Realizes P Q b c)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (ht : Tendsto s (u : Filter α) (𝓝[>] 0)) (hs : ∀ᶠ a in u, 1 ≤ S a)
    (hm : ∀ᶠ a in u, 0 < M a) (ha : Ordered A)
    (h : ∀ x, (A x).Valid f u s S Z) (hbad : ∀ x, (A x).Fails f u s S M) :
    Fintype.card ι ≤ 3 := by
  obtain ⟨R,hR,he⟩ := uniform h hs
  obtain ⟨C,hC,hc⟩ := hr.weak_count (f.movingImage_normalized hz hn) R
  have hl := dominated hm hbad (Pairs.loss (Fin 4) C)
  have hq := eventually_all.mpr fun x => (h x).aligned
  have hp := eventually_all.mpr fun x => expense_pos (f := f) ht (A x)
  obtain ⟨a,⟨hg,hg'⟩,hs,he,hl,hq,hp⟩ := ((ht.eventually hc).and
    (hs.and (he.and (hl.and (hq.and hp))))).exists
  let W := arrange A ha a
  have hw : W.Coefficients (f.toll (s a)) R (S a) (∑ y, (A y).expense f s a) :=
    ⟨hs,Finset.sum_nonneg fun x _ => hp x,fun x => (he x).1,fun x => (he x).2,
      fun x => Finset.single_le_sum (f := fun y => (A y).expense f s a) (fun y _ => hp y)
        (Finset.mem_univ x)⟩
  have ho : f.OnColumn (f.normalizeMoving Z) (s a) hg.regular W := fun x => hq x hg.regular
  have hh : f.Used W := fun x => (h x).live
  rw [← Finset.card_univ]
  exact hg' W _ _ hw hh ho Finset.univ (fun x _ =>
    (diag (s := s) ha x hg.regular).trans_lt (hl x))

end Switch
end Hierarchy.Family
end STLC3
