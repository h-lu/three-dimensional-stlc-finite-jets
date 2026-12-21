/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import STLC3.DirectionRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : ℝ → E} {W : ℝ → H} {P : H →L[ℝ] E}
    {u v a b M δ ε η ρ : ℝ} {e : E} {α r Q T : ℝ → ℝ}

variable {L : H →L[ℝ] E} {Z : ℕ → ℝ → H} {d : ℕ}

abbrev Stack (E H : Type) := WithLp 2 (E × H)

def front (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] : E →L[ℝ] Stack E H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E H)

def back (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] : H →L[ℝ] Stack E H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E H)

def stack (x : E) (y : H) := front E H x + back E H y

def collect (Y : ℝ → E) (W : ℝ → H) (t : ℝ) := stack (Y t) (W t)

lemma front_norm (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : E) :
    ‖front E H x‖ = ‖x‖ := WithLp.norm_toLp_fst 2 E H x

lemma back_norm (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : H) :
    ‖back E H y‖ = ‖y‖ := WithLp.norm_toLp_snd 2 E H y

lemma stack_eq (x : E) (y : H) : stack x y = WithLp.toLp 2 (x,y) := by
  change WithLp.toLp 2 (x,(0:H)) + WithLp.toLp 2 ((0:E),y) = _
  rw [← WithLp.toLp_add]
  simp

lemma stack_norm (x : E) (y : H) : ‖stack x y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [stack,front_norm,back_norm] using norm_add_le (front E H x) (back E H y)

lemma stack_first (x : E) (y : H) : ‖x‖ ≤ ‖stack x y‖ := by
  rw [stack_eq]
  exact WithLp.norm_fst_le E (WithLp.toLp 2 (x,y))

lemma stack_last (x : E) (y : H) : ‖y‖ ≤ ‖stack x y‖ := by
  rw [stack_eq]
  exact WithLp.norm_snd_le E (WithLp.toLp 2 (x,y))

lemma collect_ac (hy : AbsolutelyContinuousOnInterval Y a b)
    (hw : AbsolutelyContinuousOnInterval W a b) :
    AbsolutelyContinuousOnInterval (collect Y W) a b :=
  ((front E H).lipschitzWith.comp_absolutelyContinuousOnInterval hy).add
    ((back E H).lipschitzWith.comp_absolutelyContinuousOnInterval hw)

lemma collect_rate {y : E} {w : H} (hy : HasDerivAt Y y a) (hw : HasDerivAt W w a) :
    HasDerivAt (collect Y W) (stack y w) a :=
  ((front E H).hasFDerivAt.comp_hasDerivAt a hy).add
    ((back E H).hasFDerivAt.comp_hasDerivAt a hw)

end IntervalChain
end STLC3
