/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateVertical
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

def Track.diff (D : Track) (p : Pair) := D.lift p - D.H p.1
def Track.mismatch (D : Track) (p : Pair) :=
  D.F * (D.rate p - deriv D.H p.1)

lemma Track.diff_eq (D : Track) (t v : ℝ) (he : D.lift (t,D.ref t) = D.H t) :
    D.diff (t,v) = D.gap*(v-D.ref t) := by
  change D.lift (t,v) - D.H t = _
  rw [← he,Track.lift,Track.lift]
  ring

lemma first_limit (V : Ultrafilter β) :
    Tendsto (fun z : β × Pair => (z.1,z.2.1)) (box V Pair) (box V ℝ) :=
  tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

namespace Strip
variable (S : Strip V T)
include S

lemma discrepancy_F :
    ∀ᶠ z in box V ℝ, (T z.1).mismatch (atRef T z) ∈ Icc (-(2*(T z.1).fee)) 0 := by
  have hr := (S.ratio.2.comp S.atRef_limit).eventually
    (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2))
  filter_upwards [hr,S.discrepancy,S.atRef_limit.eventually S.moving] with z hr he hn
  let a := T z.1
  let y := atRef T z
  let w := a.F / a.clock y
  let d := a.clock y * (deriv a.H z.2 - a.rate y)
  have hh : a.mismatch y = -(w*d) := by
    change a.F * (a.rate y - deriv a.H z.2) = -((a.F/a.clock y)*(a.clock y*_))
    rw [← mul_assoc,div_mul_cancel₀ _ hn,← mul_neg,neg_sub]
  have h : w ∈ Ioo 0 2 := hr
  rw [hh]
  exact ⟨neg_le_neg (mul_le_mul h.2.le he.2 he.1 (by norm_num)),
    neg_nonpos.mpr (mul_nonneg h.1.le he.1)⟩

theorem mismatch :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box V Pair,
      let a := T z.1
      |a.mismatch z.2| ≤ 2*a.fee + C*|a.diff z.2| ∧
      a.mismatch z.2 ≤ C*|a.diff z.2| := by
  obtain ⟨C,r,hC,hr,hb⟩ := S.vertical_bound
  have h₁ : Tendsto (fun z : β × Pair => z.2.1) (box V Pair) (𝓝 0) :=
    tendsto_snd.comp (first_limit V)
  have h₂ : Tendsto (fun z : β × Pair => z.2.2) (box V Pair) (𝓝 0) :=
    (continuous_snd.tendsto _).comp tendsto_snd
  have h₃ := S.ref_pack.2.comp (first_limit V)
  have h₀ : |(0:ℝ)| < r := by simpa using hr
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_fst.eventually hb,h₁.abs.eventually_lt_const h₀,
    h₂.abs.eventually_lt_const h₀,h₃.abs.eventually_lt_const h₀,
    (first_limit V).eventually S.lift_ref,(first_limit V).eventually S.discrepancy_F,
    tendsto_fst.eventually S.fee]
      with z hb ht hv hw he hf hp
  let a := T z.1
  have h : a.mismatch (z.2.1,a.ref z.2.1) ∈ Icc (-(2*a.fee)) 0 := hf
  have h' : |a.mismatch z.2 - a.mismatch (z.2.1,a.ref z.2.1)| ≤ C*|a.diff z.2| := by
    rw [Track.mismatch,Track.mismatch,← mul_sub,sub_sub_sub_cancel_right,
      a.diff_eq z.2.1 z.2.2 he]
    exact hb _ ht _ _ hv hw
  change |a.mismatch _| ≤ 2*a.fee + C*|a.diff z.2| ∧ _
  rw [abs_le] at h' ⊢
  change 0 < a.fee at hp
  exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,by linarith [h.2]⟩

end Strip
end Comparison
end STLC3
