/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReferencePiece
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

variable {D : β → Row} {a f e : β × ℝ → ℝ} {p : β × ℝ → Pair}


def boost (D : β → Row) (a : β × ℝ → ℝ) (p : β × ℝ → Pair)
    (e : β × ℝ → ℝ) (z : β × ℝ) :=
  deriv (D z.1).H (a z) * (D z.1).f (a z) (p z) -
    (D z.1).g (a z) (corrected D a p e z)

namespace Pilot
variable (P : Pilot V D a p f) (E : Correction V D a p e)
include P E


lemma boost_pack : Pack V (boost D a p e) :=
  ((pack_comp (pack_dot P.regular.height) P.time P.small).mul
    (P.value P.regular P.regular.clock)).sub
    ((P.near E).value P.regular P.regular.vertical)

lemma boost_bound : ∀ᶠ z in box V ℝ, (D z.1).fee/2 ≤ boost D a p e z := by
  obtain ⟨C,hC,hc⟩ := pack_bounded (pack_comp (pack_dot P.regular.height) P.time P.small)
  have hv := relative_bound (C := C) (P.clock_error E) (tendsto_fst.eventually P.fee)
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [P.inside E,hv,hc] with z hh hv hb
  let R := D z.1
  have hl : |deriv R.H (a z) * drift D a p e z| < 1/4*R.fee := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_lt hv
  have he : boost D a p e z = R.margin (a z) (corrected D a p e z).2 +
      deriv R.H (a z) * drift D a p e z := by
    simp only [R,boost,Row.margin,drift,corrected,Row.adjusted]
    ring
  rw [he]
  have hx : 3/4*R.fee < R.margin (a z) (corrected D a p e z).2 := hh.2
  change R.fee/2 ≤ _
  linarith only [hx,(abs_lt.mp hl).1]

lemma reference {η : ℝ} (hη : 0 < η) : ∀ᶠ z in box V ℝ,
    ReferenceAt (D z.1) η ((D z.1).L 0*f z) 1 (boost D a p e z)
      (fun s => a (z.1,s)) (fun s => (corrected D a p e (z.1,s)).2) z.2 := by
  have h₀ : Tendsto (fun z => (z.1,a z)) (box V ℝ) (box V ℝ) := tendsto_fst.prodMk P.small
  have he := relative_bound (C := 1) (P.clock_error E) (tendsto_fst.eventually P.fee)
    (half_pos hη)
  filter_upwards [P.position_eq E,P.clock,h₀.eventually (pack_analytic P.regular.height),
    he,P.boost_bound E] with z hx ht hh he hk
  refine ⟨ht.differentiableAt,?_,?_,?_⟩
  · rw [mul_one]
    exact hx
  · rw [mul_one]
    change HasDerivAt _ ((D z.1).g (a z) (corrected D a p e z) + boost D a p e z) _
    rw [boost,add_sub_cancel]
    exact hh.differentiableAt.hasDerivAt.comp z.2 ht
  · rw [mul_one,ht.deriv]
    rw [one_mul,div_mul_eq_mul_div,mul_div_assoc] at he
    exact he.le.trans (mul_le_mul_of_nonneg_left hk hη.le)

end Pilot
end Comparison
end STLC3
