/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualClasses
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


lemma live_chain (P : Fin n → Fin n → Prop)
    (hj : f.Live j) (hj' : f.Live j') (hlt : j < j')
    (step : ∀ u v, u ∈ Icc j j' → v ∈ Icc j j' → f.Live u → f.Live v → u < v →
      (∀ w, u < w → w < v → ¬f.Live w) → P u v)
    (combine : ∀ u w v, u ∈ Icc j j' → v ∈ Icc j j' → f.Live u → f.Live w → f.Live v →
      w ∈ Ioo u v → P u w → P w v → P u v) : P j j' := by
  let Q := fun u v => f.Live u → f.Live v → P u v
  suffices Q j j' from this hj hj'
  refine interval_induction Q j j' ?_ hlt
  intro u v hu hv huv ih hlu hlv
  by_cases hd : ∃ w ∈ Ioo u v, f.Live w
  · obtain ⟨w,hw,hh⟩ := hd
    exact combine u w v hu hv hlu hh hlv hw ((ih w hw).1 hlu hh) ((ih w hw).2 hh hlv)
  exact step u v hu hv hlu hlv huv (fun w h₁ h₂ he => hd ⟨w,⟨h₁,h₂⟩,he⟩)

def Level (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) :=
  ∀ ρ ∈ Icc (0:ℝ) 1, (f.spot C j ρ).Low f.baseCharge

lemma linked_low (h : (f.leg C j).Links (f.leg C j')) :
    (f.spot C j 1).Low f.baseCharge ↔ (f.spot C j' 0).Low f.baseCharge := by
  unfold FastSector.Spot.Low
  rw [h.y,h.z]

end Hierarchy.Family

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

namespace SeparatedPowers
variable (P : h.SeparatedPowers V Ξ l r) (W : h.Window V l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X) (hp : C.flip = V.sy)
include P W

include A hc hr hp

lemma forward (he : C.ε < 0) (hj : h.Present l r j) (hj' : h.Present l r j')
    (hlt : j ≤ j') (hl : f.Level C j) : f.Level C j' := by
  rcases hlt.eq_or_lt with rfl|hlt
  · exact hl
  suffices f.Level C j → f.Level C j' from this hl
  refine live_chain (fun u v => f.Level C u → f.Level C v) hj.2 hj'.2 hlt ?_
    (fun _ _ _ _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁)
  intro u v _ hv _ h₂ huv hh hu ρ hρ
  have hs := (linked_low (Record.links C huv hh)).mp (hu _ (right_mem_Icc.mpr zero_le_one))
  exact P.propagate W A hc hr hp ⟨hj.1.between hj'.1 hv,h₂⟩ (left_mem_Icc.mpr zero_le_one)
    hρ hs (mul_nonneg (neg_nonneg.mpr he.le) (sub_nonneg.mpr hρ.1))

lemma backward (he : 0 < C.ε) (hj : h.Present l r j) (hj' : h.Present l r j')
    (hlt : j ≤ j') (hl : f.Level C j') : f.Level C j := by
  rcases hlt.eq_or_lt with rfl|hlt
  · exact hl
  suffices f.Level C j' → f.Level C j from this hl
  refine live_chain (fun u v => f.Level C v → f.Level C u) hj.2 hj'.2 hlt ?_
    (fun _ _ _ _ _ _ _ _ _ h₁ h₂ => h₁ ∘ h₂)
  intro u v hu _ h₁ _ huv hh hv ρ hρ
  have hs := (linked_low (Record.links C huv hh)).mpr (hv _ (left_mem_Icc.mpr zero_le_one))
  exact P.propagate W A hc hr hp ⟨hj.1.between hj'.1 hu,h₁⟩ (right_mem_Icc.mpr zero_le_one)
    hρ hs (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he.le) (sub_nonpos.mpr hρ.2))

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
