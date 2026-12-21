/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowClock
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

variable {rev : Bool} {γ : ℝ}


structure Holding (R : Row) (η C : ℝ) (p : Pair) : Prop where
  base : 0 < R.d 0
  horizontal : -R.a p.1 (R.space p) ∈ Icc 0 C
  vertical : R.d 0/8 ≤ -R.g p.1 (R.space p)
  clock : |R.f p.1 (R.space p)| ≤ η*(-R.g p.1 (R.space p))

lemma Holding.step (h : Holding R η C p) (hp : p ∈ R.zone δ) (hτ : 0 < τ) :
    Step R plain (R.zone δ) η C τ (τ/8*R.centreD) p p := by
  refine Or.inr ⟨τ,-R.a p.1 (R.space p),1,fun _ => 1,fun _ => p.1,fun _ => p.2,
    fun _ => -R.g p.1 (R.space p),⟨hτ,le_rfl⟩,h.horizontal,.inr rfl,plain_writes _,
    rfl,rfl,fun _ _ => hp,continuousOn_const,?_,?_⟩
  · intro _ _
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact ⟨le_trans (div_nonneg h.base.le (by norm_num)) h.vertical,
      mul_le_mul_of_nonneg_left h.vertical hτ.le⟩
  intro s _
  refine ⟨differentiableAt_const _,?_,?_,?_⟩
  · simp only [Row.space,mul_one,add_neg_cancel]
    exact hasDerivAt_const _ _
  · simp only [Row.space,mul_one,add_neg_cancel]
    exact hasDerivAt_const _ _
  · rw [deriv_const,mul_one,zero_sub,abs_neg]
    exact h.clock

lemma Corridor.small_zone (H : Corridor V D) (hδ : 0 < δ) :
    ∀ᶠ z in box V ℝ, ∀ x ∈ (D z.1).band z.2, (z.2,x) ∈ (D z.1).zone δ := by
  have ht : Tendsto (@Prod.snd β Pair) (box V Pair) (𝓝 0) := tendsto_snd
  have hh := ht.norm.eventually_lt_const (by simpa using hδ : ‖(0:Pair)‖ < δ)
  filter_upwards [H.over_band hh] with z hz x hx
  have he := hz x hx
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at he
  exact he

lemma Corridor.bounded (H : Corridor V D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box V ℝ, ∀ x ∈ (D z.1).band z.2,
      |(D z.1).a z.2 ((D z.1).H z.2,x)| ≤ C := by
  obtain ⟨C,hC,hh⟩ := pack_bounded (H.region.offset.value H.region H.region.horizontal)
  refine ⟨C,hC,?_⟩
  filter_upwards [H.over_band hh] with z hz x hx
  simpa only [Row.atOffset,Row.space,Row.place,add_sub_cancel] using hz x hx

end Comparison
end STLC3
