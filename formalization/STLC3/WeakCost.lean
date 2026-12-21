/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteScale
public import STLC3.FreeCenter
public import STLC3.SwitchWeak
public import STLC3.StrictPairs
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


def cost (f : Family B D F i X univ K) (p : Switch ℝ n) :=
  along tiny (p.expense f id)
def gain (f : Family B D F i X univ K) (p : Switch ℝ n) :=
  along tiny (p.diagonal f id)
def AtPrice (f : Family B D F i X univ K) (r : Fin n) (p : Switch ℝ n) :=
  (∀ z, f.scale z p.j = f.scale z r) ∧ (∀ z, f.scale z p.k = f.scale z r)
def Heavy (p : Switch ℝ n) :=
  1 ≲ₐ along tiny p.l ∨ 1 ≲ₐ along tiny p.h

lemma cost_nn (f : Family B D F i X univ K) (p : Switch ℝ n) :
    0 ≤ p.cost f := along_nn.mpr (expense_pos (s := id) tiny_le p)

omit [LinearOrder ι] in
lemma loss_upper [Fintype ι] (hy : 0 < along tiny M)
    (h : ∀ x, (A x).cost f ≲ₐ along tiny M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in tiny, ∀ x, (A x).expense f id a ≤ C*M a := by
  apply list_upper hy
  intro x
  change max ((A x).cost f) 0 ≲ₐ along tiny M
  rw [max_eq_left (cost_nn _ _)]
  exact h x

theorem weak_cost [Fintype ι] (hr : f.Realizes P Q b c)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (hm : 0 < along tiny M) (ha : Ordered A)
    (h : ∀ x, (A x).Valid f tiny id (fun _ => 1) Z)
    (he : ∀ x, (A x).cost f ≲ₐ along tiny M)
    (hd : ∀ x, ¬ max (-(A x).gain f) 0 ≲ₐ along tiny M) :
    Fintype.card ι ≤ 3 := by
  obtain ⟨R,hR,hu⟩ := uniform h (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨K,hK,hk⟩ := loss_upper hm he
  obtain ⟨C,hC,hc⟩ := hr.weak_count (f.movingImage_normalized hz hn) R
  have hl := eventually_all.mpr fun x =>
    smaller_than (hd x) (Pairs.loss (Fin 4) C * K)
  have hq := eventually_all.mpr fun x => (h x).aligned
  obtain ⟨a,⟨hg,hg'⟩,hu,hk,hl,hq,hp⟩ := ((hc.filter_mono tiny_le).and
    (hu.and (hk.and (hl.and (hq.and (along_pos.mp hm)))))).exists
  let W := arrange A ha a
  have hw : W.Coefficients (f.toll a) R 1 (K*M a) :=
    ⟨le_rfl,mul_nonneg hK hp.le,fun x => (hu x).1,fun x => (hu x).2,hk⟩
  have ho : f.OnColumn (f.normalizeMoving Z) a hg.regular W := fun x => hq x hg.regular
  have hh : f.Used W := fun x => (h x).live
  rw [← Finset.card_univ]
  refine hg' W _ _ hw hh ho Finset.univ (fun x _ => ?_)
  rw [mul_one,← mul_assoc]
  exact (diag (s := id) (a := a) ha x hg.regular).trans_lt (hl x)

end Switch
end Hierarchy.Family
end STLC3
