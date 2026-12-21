/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PulledVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open PlaneWeight Visit Sheet 
variable {w : PlaneWeight} {L : ℕ} {M : Value tiny} {y : Fin n}

namespace LocalPair
variable (A : LocalPair f C j j' w L)


theorem build (A : Focus C w 0 L) (hl : w.y ≤ L) (he : j < j')
    (hs : ∀ᶠ s in tiny, A.site (s,0) = (f.spot C j 1).q s)
    (hr : AxisChoice.Ready F X)
    (ha : ∀ y ∈ Icc j j', f.Live y → w.Allows (V.δ w (i y)) L (C.G (i y)))
    (hz : ∀ y ∈ Ioo j j', f.Live y → V.δ w (i y) = 0) :
    ∃ E : LocalPair f C j j' w L, ∀ y ∈ Icc j j', f.Live y → E.factor y = V.factor w (i y) := by
  have H₀ (y : Fin n) : ∃ (d : ℝ → ℝ) (U : ℝ × Space → Space),
      A.Tracks (i y) d U ∧ (y ∈ Icc j j' → f.Live y → d = fun s => s^(V.δ w (i y))) := by
    by_cases hy : y ∈ Icc j j' ∧ f.Live y
    · obtain ⟨D⟩ := Lens.model hr hl (Nat.zero_le _) (Nat.zero_le _) (ha _ hy.1 hy.2)
      exact ⟨_,_,A.active D,fun _ _ => rfl⟩
    obtain ⟨U,hU⟩ := A.inactive hl (i y)
    exact ⟨_,U,hU,fun h₁ h₂ => (hy ⟨h₁,h₂⟩).elim⟩
  choose d U hu hd using H₀
  have h₁ : ∀ᶠ s in tiny, A.φ (s,0) = (after f j).q s := by
    filter_upwards [hs,(Record.after_limit f j).eventually C.return_state] with s ht hv
    rw [Focus.φ,Function.comp_apply,ht,origin,hv]
  have h₂ (y) (hy : y ∈ Ioo j j') :
      Tendsto (fun s => f.dur s y / d y s) (tiny : Filter ℝ) (𝓝 0) := by
    by_cases hm : f.Live y
    · rw [hd _ (Ioo_subset_Icc_self hy) hm,hz _ hy hm]
      simp only [pow_zero,div_one]
      have ht := (component f.dur_analytic y).continuousAt.tendsto
      rw [f.dur_zero,Pi.zero_apply] at ht
      exact ht.comp tiny_limit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(f.dead_zero hm).filter_mono tiny_le] with s h
    rw [h,zero_div]
  let E : ScaledPair f tiny id j j' Space := ⟨he,tendsto_id.mono_left tiny_le,
    A.φ,h₁,d,U,fun y _ => (hu y).scale,fun y _ => (hu y).pos,h₂⟩
  refine ⟨⟨E,A,rfl,hs,fun y _ => hu y⟩,?_⟩
  intro y hy hm
  change along tiny (d y) = _
  rw [hd _ hy hm]
  rfl

end LocalPair
end Hierarchy.Family

end STLC3
