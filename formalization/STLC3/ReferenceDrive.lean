/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThreeSteps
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

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}


structure Driving (V : Ultrafilter β) (D : β → Row) : Prop where
  region : Region V D
  travel : Stable V (view D Row.L)
  height : Stable V (view D Row.d)
  nonnegative : ∀ᶠ i in V, 0 ≤ (D i).L 0
  positive : ∀ᶠ i in V, 0 < (D i).d 0

def side (rev : Bool) (x : ℝ) := if rev then 0 ≤ x else x ≤ 0

def Room (V : Ultrafilter β) (D : β → Row) (rev : Bool) :=
  ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ z in box V ℝ, ∀ x : ℝ, |x| ≤ b*(D z.1).L 0 →
    side rev x → c*(D z.1).d 0 ≤ (D z.1).marginAt (z.2,x)

lemma growth_nonneg {f g : ℝ → ℝ} {d : ℝ} (hC : 0 < C) (hd : 0 ≤ d)
    (hx : C*|x| ≤ 1/2) (hf : f 0 = 0)
    (he : ∀ t : ℝ, |t| ≤ |x| → HasDerivAt f (g t) t ∧ |g t| ≤ C*(d + |f t|)) :
    |f x| ≤ (2*C*|x|)*d := by
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] d) (𝓝 d) := nhdsWithin_le_nhds
  apply ge_of_tendsto (ht.const_mul (2*C*|x|))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h : d < a := ha
  exact error_growth (g := g) hC (hd.trans_lt h) hx hf (fun t hy =>
    ⟨(he t hy).1,(he t hy).2.trans (mul_le_mul_of_nonneg_left (add_le_add h.le le_rfl) hC.le)⟩)

lemma Driving.drive (h : Driving V D) :
    ∀ᶠ z in box V ℝ,
      (D z.1).L 0 / 2 ≤ (D z.1).L z.2 ∧ (D z.1).L z.2 ≤ 2*(D z.1).L 0 := by
  obtain ⟨g,_,ht,he⟩ := h.travel.factor
  have hh := ht.eventually (Icc_mem_nhds (by norm_num : (1/2:ℝ) < 1) (by norm_num : (1:ℝ) < 2))
  filter_upwards [hh,he,tendsto_fst.eventually h.nonnegative] with z hg he hp
  change (D z.1).L z.2 = (D z.1).L 0 * g z at he
  rw [he,div_eq_mul_one_div,mul_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left hg.1 hp,mul_le_mul_of_nonneg_left hg.2 hp⟩

lemma Driving.margin (h : Driving V D) :
    ∀ᶠ z in box V ℝ, (D z.1).d 0 / 2 ≤ (D z.1).d z.2 ∧
      (D z.1).d z.2 ≤ 2*(D z.1).d 0 := by
  filter_upwards [h.height.comparable,h.height.positive h.positive,
    tendsto_fst.eventually h.positive] with z hz ht hp
  rw [abs_of_pos ht,abs_of_pos (show 0 < view D Row.d (z.1,0) from hp)] at hz
  exact hz

end Comparison
end STLC3
