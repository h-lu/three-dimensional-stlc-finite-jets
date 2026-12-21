/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchChoice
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


lemma gain :
    along tiny G.c * (H.choice e).gain f =
      reward (G.speed x 1) (G.speed y 0) (G.bracket x y) := by
  have hd : (H.choice e).gain f =
      along tiny (H.choice e).l * along tiny (H.choice e).h *
        along tiny (fun s => f.skew s (H.idx x) (H.idx y)) := by
    rw [← along_mul,← along_mul,Switch.gain,along_eq]
    filter_upwards [((H.neighbors e.step).no_gap).filter_mono tiny_le] with s hs
    simp only [Switch.diagonal,id_eq,choice,hs,mul_zero,sub_zero]
  rw [hd,H.left_coeff,H.right,H.bracket e.step,reward,Portion.lo,Portion.hi]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma strict (h : 0 < (H.choice e).gain f ∧
    along tiny (f.common r) ≪ₐ (H.choice e).gain f) : G.strict x y := by
  rw [Portion.strict,← H.gain e,H.price]
  exact ⟨mul_pos H.positive h.1,h.2.mul_left _⟩

lemma weak (hx : 1 ≲ₐ G.speed x 1) (hy : 1 ≲ₐ G.speed y 0)
    (h : max (-(H.choice e).gain f) 0 ≲ₐ along tiny (f.common r) * along tiny D₀) :
    max (G.bracket x y) 0 ≲ₐ along tiny G.ξ * along tiny D₀ := by
  have hp := h.mul_left (along tiny G.c)
  rw [← mul_assoc,← H.price,mul_max_of_nonneg _ _ H.positive.le,mul_neg,H.gain,
    mul_zero,reward,neg_neg] at hp
  rcases le_total (G.bracket x y) 0 with hq|hq
  · rw [max_eq_right hq]; exact no_size _
  rw [max_eq_left hq]
  have hu : 1 ≲ₐ min (G.speed x 1) (G.speed y 0) := by
    rcases le_total (G.speed x 1) (G.speed y 0) with ha|ha
    · rw [min_eq_left ha]; exact hx
    rw [min_eq_right ha]; exact hy
  have hr := sq_mono hu
  rw [one_pow] at hr
  have hz := (e.small.mul_bound e.small').trans hr
  have hw := hz.right (G.speed x 1 * G.speed y 0)
  rw [div_self (mul_pos e.left e.right).ne'] at hw
  have hf := hw.mul_right (G.bracket x y)
  rw [one_mul] at hf
  apply hf.trans
  rw [max_eq_left (mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos e.left e.right).le) hq)] at hp
  exact hp

end Drawn
end Hierarchy.Family
end STLC3
