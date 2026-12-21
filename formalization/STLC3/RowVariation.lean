/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GuideHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {j : Column}
    {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {a b : β × I → ℝ} {p q : β × I → Pair}


def Row.verticalGain (D : Row) (t : ℝ) (p : Pair) := deriv D.H t * D.f t p - D.g t p
def Row.horizontalGain (D : Row) (t : ℝ) (p : Pair) := deriv D.A t * D.f t p - D.a t p

lemma bilinear_bound {x y z u v c d a b : ℝ}
    (hc : |x| ≤ c) (hd : |y-z| ≤ d*b) (ha : |u-v| ≤ a*b) :
    |(x*y-u)-(x*z-v)| ≤ (c*d+a)*b := by
  rw [show x*y-u-(x*z-v) = x*(y-z)-(u-v) by ring,add_mul,mul_assoc]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)) ha

namespace Near
variable (hp : Near V D a p) (hq : Near V D a q) (hd : Region V D)
include hp hq hd

lemma gains :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box V I,
      let R := D z.1
      |R.verticalGain (a z) (p z) - R.verticalGain (a z) (q z)| ≤ C*‖p z-q z‖ ∧
      |R.horizontalGain (a z) (p z) - R.horizontalGain (a z) (q z)| ≤ C*‖p z-q z‖ := by
  obtain ⟨L,hL,hl⟩ := hp.variation hq hd.clock
  obtain ⟨M,hM,hm⟩ := hp.variation hq hd.vertical
  obtain ⟨N,hN,hn⟩ := hp.variation hq hd.horizontal
  obtain ⟨J,hJ,hj⟩ := pack_bounded (pack_comp (pack_dot hd.height) hp.time hp.small)
  obtain ⟨K,hK,hk⟩ := pack_bounded (pack_comp (pack_dot hd.position) hp.time hp.small)
  refine ⟨max (J*L+M) (K*L+N),lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [hl,hm,hn,hj,hk] with z hl hm hn hj hk
  exact ⟨(bilinear_bound hj hl hm).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _)),
    (bilinear_bound hk hl hn).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _))⟩

end Near

lemma scaled_small {α : Type} {l : Filter α} {f g a : α → ℝ} {C : ℝ}
    (hg : Tendsto (fun z => g z/a z) l (𝓝 0))
    (hf : ∀ᶠ z in l, |f z| ≤ C*|g z|) :
    Tendsto (fun z => f z/a z) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun z => C * |g z/a z|) ?_ (by simpa using hg.abs.const_mul C)
  filter_upwards [hf] with z hz
  rw [Real.norm_eq_abs,abs_div,abs_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hz (abs_nonneg _)

end Comparison
end STLC3
