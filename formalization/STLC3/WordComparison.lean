/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PaddedEndpoint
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

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

def excess (f : Family B D F i X univ K) (b : ℝ≥0) (s : ℝ) (t : Times n) :=
  let q := endpoint i X (f.start s) t - f.stop s
  F.Z q + (charge (f.toll s) t-charge (f.toll s) (f.dur s)) + b*‖F.P q‖

lemma Scene.compare (A : f.Scene b α μ R k) :
    ∀ᶠ s in tiny, ∀ t : Times n, (∀ j, 0 ≤ t j) → (∑ j, t j) ≤ A.stage.left.T →
      0 ≤ f.excess b s t := by
  filter_upwards [A.actual.observe.filter_mono tiny_le,f.price_times.filter_mono tiny_le]
    with s hs hp t ht he
  obtain ⟨o⟩ := hs
  have hw := o.forward.optimal
  unfold priced at hw
  have hc := Times.offer hw (t' := t) hw.source ⟨positive.mpr ht,by rwa [Times.time]⟩
  have hv := hw.eq.le.trans (PriceData.value_le _ _ _ _ _ hc)
  have hh (u : Times n) : f.price s * (plan i (f.coeffs s) u).cost = charge (f.toll s) u := by
    simp only [Times.cost,Finset.mul_sum,← mul_assoc,hp,charge]
  simp only [Frame.objective,Plan.record,Times.finish,hh] at hv
  have hd := dist_triangle o.x (F.P (f.stop s)) (F.P (endpoint i X (f.start s) t))
  rw [dist_eq_norm,dist_eq_norm,dist_comm,dist_eq_norm] at hd
  unfold excess
  dsimp only
  rw [map_sub,map_sub]
  unfold stop at *
  linarith only [hv,mul_le_mul_of_nonneg_left hd b.coe_nonneg]

lemma Scene.compare_small (A : f.Scene b α μ R k) {u : ℝ → Times n}
    (hu : Tendsto u tiny (𝓝 0)) (hp : ∀ᶠ s in tiny, ∀ j, 0 ≤ u s j) :
    ∀ᶠ s in tiny, 0 ≤ f.excess b s (u s) := by
  have ht : Tendsto (fun s => ∑ j, u s j) tiny (𝓝 0) := by
    have hc : Continuous (fun t : Times n => ∑ j, t j) := by fun_prop
    simpa using! (hc.tendsto 0).comp hu
  filter_upwards [A.compare,hp,ht.eventually_le_const A.stage.left.pos] with s hs hh he
  exact hs (u s) hh he

lemma excess_vertical (b : ℝ≥0) (f : Family B D F i X univ K) {s c : ℝ} {t : Times n}
    (he : endpoint i X (f.start s) t = f.stop s+c • F.ez) :
    f.excess b s t = c + (charge (f.toll s) t-charge (f.toll s) (f.dur s)) := by
  simp [excess,he,Frame.ez]

end Hierarchy.Family

end STLC3
