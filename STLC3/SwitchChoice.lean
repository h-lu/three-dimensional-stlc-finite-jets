/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchEdge
import Mathlib.Tactic.Module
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

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

namespace Drawn
variable (H : Drawn f G r)

variable (e : G.Edge x y)


/-- The actual two duration variations and the coefficient of the
Euler derivative s d/ds. The factor w converts the group derivative. -/
def choice : Switch ℝ n where
  j := H.idx x
  k := H.idx y
  σ s := Scale.repr (G.turn x y) s * G.w s
  l s := Scale.repr (G.lo x y) s * G.d (G.l x) s
  h s := -Scale.repr (G.hi x y) s * G.d (G.l y) s
  lt := (H.neighbors e.step).lt

lemma aligns : ∀ᶠ s in tiny, (H.choice e).Aligns f id H.line s := by
  refine (H.neighbors e.step).aligns rfl rfl H.line_analytic H.nonzero ?_
  filter_upwards [e.plane,H.pull_line x,H.pull_map x,H.tangent x,H.before x,H.next e.step]
    with s ⟨t,ht⟩ hl hp hj hv hw
  have hh := congrArg (H.pullAt x s) ht
  change _ = H.pullAt x s (t • G.F.point 0 1) at hh
  rw [hj,hv,hw,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_smul,
    map_smul,map_smul,hp,hp,hp,hl,smul_smul,smul_smul,smul_smul,smul_smul] at hh
  exact ⟨t*(G.c s)⁻¹,hh⟩

lemma left_coeff : along tiny (H.choice e).l = G.lo x y * along tiny (G.d (G.l x)) := by
  simp only [choice,along_mul,along_repr]

lemma right : along tiny (H.choice e).h = -G.hi x y * along tiny (G.d (G.l y)) := by
  simp only [choice,along_mul,along_neg,along_repr]

lemma heavy (h : G.costly x y) : (H.choice e).Heavy := by
  rw [Switch.Heavy,H.left_coeff,H.right,neg_mul,Dominated.neg_right,mul_comm (G.hi x y),
    mul_comm (G.lo x y)]
  exact h

lemma valid : (H.choice e).Valid f tiny id (fun _ => 1) H.line := by
  refine ⟨⟨H.live _,H.live _⟩,H.aligns e,?_⟩
  let g := H.choice e
  have ha : along tiny (fun s => |g.l s| + |g.h s| + |g.σ s|) ≲ₐ 1 := by
    rw [along_add,along_add,along_abs,along_abs,along_abs,H.left_coeff e,H.right e]
    have he : along tiny g.σ = G.turn x y * along tiny G.w := by
      simp only [g,choice,along_mul,along_repr]
    rw [he]
    exact ((Dominated.abs_left.mpr (e.lo.mul_bound (H.size _).2)).add
      (Dominated.abs_left.mpr ((Dominated.neg_left.mpr e.hi).mul_bound (H.size _).2))).add
        (Dominated.abs_left.mpr (e.turn.mul_bound e.weight))
  obtain ⟨C,hC,hc⟩ := at_most ha
  refine ⟨C,zero_le_one.trans hC,?_⟩
  filter_upwards [hc] with s hs
  rw [mul_one]
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hs,
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hs⟩

lemma same_price : (H.choice e).AtPrice f r := ⟨H.group _,H.group _⟩

lemma expense : (H.choice e).cost f =
    along tiny (fun s => f.toll s (H.idx x))*|G.lo x y * along tiny (G.d (G.l x))| +
    along tiny (fun s => f.toll s (H.idx y))*|-G.hi x y * along tiny (G.d (G.l y))| := by
  unfold Switch.cost Switch.expense
  rw [along_add,along_mul,along_mul,along_abs,along_abs,
    H.left_coeff e,H.right e]
  rfl

lemma price_cost : (H.choice e).cost f ≲ₐ along tiny (f.common r) := by
  rw [H.expense e]
  exact ((H.cost x).mul_bound (Dominated.abs_left.mpr (e.lo.mul_bound (H.size _).2))).add
    ((H.cost y).mul_bound (Dominated.abs_left.mpr
      ((Dominated.neg_left.mpr e.hi).mul_bound (H.size _).2)))

lemma small_cost (h : ∀ a, along tiny (G.d a) ≲ₐ along tiny D₀) :
    (H.choice e).cost f ≲ₐ along tiny (f.common r) * along tiny D₀ := by
  rw [H.expense e]
  exact ((H.cost x).mul (Dominated.abs_left.mpr (e.lo.unit_mul (h _)))).add
    ((H.cost y).mul (Dominated.abs_left.mpr ((Dominated.neg_left.mpr e.hi).unit_mul (h _))))

end Drawn
end Hierarchy.Family
end STLC3
