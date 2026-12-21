/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Tame.Preparation
namespace Short
variable {δ' γ : ℝ}

variable {P : Model D v} {U : Sample A H}

lemma lower (ht : 0 < t) (hs : 1/2 < 1+w.1)
    (ha : |A t|/2 ≤ |A (dilate (t,w.1))|)
    (hh : |w.2.2-A (dilate (t,w.1))/width A t| < 1/4) :
    width A t ≤ 8*‖place A t w‖ := by
  have h₁ : |width A t*w.2.2| ≤ ‖place A t w‖ := by
    simpa only [place,coordinates,Real.norm_eq_abs] using (norm_fst_le (place A t w))
  have h₂ : |t*(1+w.1)| ≤ ‖place A t w‖ := by
    simpa only [place,coordinates,Real.norm_eq_abs] using
      ((norm_fst_le (place A t w).2).trans (norm_snd_le (place A t w)))
  have hw := width_pos A ht
  have hp := mul_lt_mul_of_pos_left hh hw
  rw [← abs_of_pos hw,← abs_mul,abs_of_pos hw,mul_sub,mul_div_cancel₀ _ hw.ne'] at hp
  have hc := abs_sub_abs_le_abs_sub (A (dilate (t,w.1))) (width A t*w.2.2)
  rw [abs_sub_comm] at hc
  rw [abs_of_pos (mul_pos ht (by linarith))] at h₂
  unfold width at *
  linarith only [h₁,h₂,hp,hc,ha,mul_lt_mul_of_pos_left hs ht]

lemma lower_box (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    ∀ᶠ z in box tiny Space, width A z.1 ≤ 8*‖place A z.1 (relative P U z)‖ := by
  have ht := pack_input (pack_fst tiny ℝ Pair) (Eventually.of_forall fun _ => rfl)
  have hh := pack_input ((pack_snd tiny ℝ Pair).linear (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (Eventually.of_forall fun _ => rfl)
  have hw : Tendsto (fun z : ℝ × Space => (z.1,z.2.1)) (box tiny Space) (box tiny ℝ) :=
    tendsto_fst.prodMk ht
  filter_upwards [hw.eventually (position P U),hw.eventually
    (radius_stable h.known).comparable,tendsto_fst.eventually tiny_pos,
    ht.eventually_const_lt (show -(1/2:ℝ) < 0 by norm_num),
    hh.abs.eventually_lt_const (show |(0:ℝ)| < 1/4 by norm_num)] with z he hc hp hs hz
  simp only [Function.comp_apply,dilate_zero] at hc
  refine lower hp (by change 1/2 < 1+z.2.1; linarith) hc.1 ?_
  change |(z.2.2.2 + (row P U z.1).A z.2.1)-A (dilate (z.1,z.2.1))/width A z.1| < 1/4
  rw [he.1,add_sub_cancel_right]
  exact hz

end Short
end Channel
end MonotoneChart
end STLC3
