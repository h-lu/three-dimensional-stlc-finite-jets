/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlaneWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}

namespace View
variable (V : View H) (w : PlaneWeight)

def δ (i : Label m) := w.lag (X.vertex i 0 ≠ 0) (V.order i)
def factor (i : Label m) := grain^(V.δ w i)

lemma factor_pos (i : Label m) : 0 < V.factor w i := pow_pos grain_pos _
lemma factor_named (i : Label m) : Named (V.factor w i) := grain_named _
lemma factor_small (i : Label m) : V.factor w i ≲ₐ 1 := by
  simpa only [pow_zero] using! grain_below (Nat.zero_le (V.δ w i))

lemma fast_factor (hi : X.vertex i 0 ≠ 0) : V.factor w i ≲ₐ w.R :=
  grain_below (w.lower hi _)

lemma side_factor (i : Label m) :
    V.factor w i * AxisChoice.size (V.order i) w.R ≲ₐ w.S :=
  below (mul_nonneg (V.factor_pos _ _).le (AxisChoice.size_nonneg _ w.rpos.le)) (w.order _ _)

lemma reference_index (hr : AxisChoice.Ready F X) : V.δ w V.ref.val = w.x := by
  rw [δ,V.ref_order hr,PlaneWeight.lag,w.live_time V.ref_moving]
  simp [PlaneWeight.sideTime]

lemma carrier_index (he : w.reflects ν) (hc : V.Carrier i ν) :
    ∃ k, V.order i = some k ∧ 0 < V.δ w i ∧ V.δ w i + w.x*k = w.y := by
  obtain ⟨k,ho,ht,hh⟩ := hc
  have hl : w.x*k < w.y := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ν.d)
    rw [mul_assoc,← show w.x*ν.n = w.y*ν.d from he]
    exact Nat.mul_lt_mul_of_pos_left ht w.positive
  have hs : w.radTime (X.vertex i 0 ≠ 0) ≤ w.y - w.x*k := by
    by_cases hv : X.vertex i 0 ≠ 0
    · rw [w.live_time hv]
      have hm := Nat.mul_le_mul_left w.x (hh hv)
      rw [← mul_assoc,he, Nat.mul_succ] at hm
      have hh' := Nat.le_of_mul_le_mul_right hm ν.pos
      omega
    rw [w.slow_time hv]; exact Nat.zero_le _
  refine ⟨k,ho,?_⟩
  rw [δ,ho,PlaneWeight.lag,PlaneWeight.sideTime,Option.elim_some,max_eq_right hs]
  omega

end View
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace GroupWord
variable (G : GroupWord f κ N) (V : View H) {x y : Fin N} {e : κ}

lemma view_factors (w : PlaneWeight) :
    (G.inBox V).TimeFactors (V.order ∘ G.letter) w.R w.S (V.factor w ∘ G.letter) := by
  have he (b : κ) : (G.inBox V).baseTime w.R b =
      grain^(w.radTime (X.vertex (G.letter b) 0 ≠ 0)) := by
    by_cases hx : X.vertex (G.letter b) 0 ≠ 0
    · rw [FlowWord.fast_base ((G.box_fast V b).mpr hx),w.live_time hx]
      rfl
    have hs : (G.inBox V).Y b 0 = 0 := not_ne_iff.mp (fun hh => hx ((G.box_fast V b).mp hh))
    rw [FlowWord.slow_base hs,w.slow_time hx,pow_zero]
  refine ⟨fun _ => V.factor_named _ _,fun _ => V.factor_pos _ _,?_,fun _ => w.order _ _,?_⟩
  · intro b
    rw [he]
    exact grain_mono (le_max_left ..)
  intro b
  rw [he]
  exact (w.sharp (X.vertex (G.letter b) 0 ≠ 0) (V.order (G.letter b))).imp (congrArg (grain^·)) id

end GroupWord
end Hierarchy.Family

end STLC3
