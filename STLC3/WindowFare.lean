/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowCosts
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

namespace Node
variable {h : f.Node a I} {V : View H} {C : Finset Power} {ν : Power}
variable {w : PlaneWeight} {Q : ℝ → State}
variable {t A₀ L : ℕ} {p : Fin B} {d : Label m}

lemma price_order (h : f.Node a I) (p : Fin B) :
    ∃ z : ℕ, 0 < z ∧ h.groupCharge p ≲ₐ grain^z ∧ grain^z ≲ₐ h.groupCharge p := by
  let j := (h.group p).r
  have ha : AnalyticAt ℝ (f.common j) 0 :=
    (f.scale_analytic j).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ht : Tendsto (f.common j) (tiny : Filter ℝ) (𝓝 0) := by
    have he := ha.continuousAt.tendsto.comp tiny_limit
    rwa [show f.common j 0 = 0 from f.scale_zero j] at he
  exact real_order ha (h.group p).positive.ne' (infinitesimal.mpr ht)

lemma min_index (h : f.Node a I) (V : View H) (w : PlaneWeight) :
    ∃ d ∈ I, ∀ c ∈ I, V.δ w d ≤ V.δ w c := by
  have := Fin.nontrivial_iff_two_le.mpr h.size
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ (V.δ w ∘ I.get)
    Finset.univ_nonempty
  refine ⟨I.get x,List.get_mem _ _,?_⟩
  intro d hd
  obtain ⟨y,rfl⟩ := List.mem_iff_get.mp hd
  exact hx y (Finset.mem_univ _)

/-- t is the least time exponent. The largest scaled price has order A₀
and is attained at a letter of time exponent t in the last group. -/
structure Fare (h : f.Node a I) (V : View H) (w : PlaneWeight)
    (l r t A₀ : ℕ) (p : Fin B) : Prop where
  early : l ≤ p.val
  last : r = p.val+1
  least : ∀ d ∈ I, t ≤ V.δ w d
  hit : ∃ x : Fin (h.count p), V.δ w (i (h.index p x)) = t
  upper : grain^t * h.groupCharge p ≲ₐ grain^A₀
  lower : grain^A₀ ≲ₐ grain^t * h.groupCharge p
  width : w.y ≤ A₀

lemma Weighted.fare (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k)
    (hc : f.Common) (hr : AxisChoice.Ready F X) (hp : l < r) :
    ∃ t A₀ p, h.Fare V w l r t A₀ p := by
  have hb := W.bound
  let p : Fin B := ⟨r-1,by omega⟩
  have he : r = p.val+1 := by dsimp [p]; omega
  obtain ⟨d,hd,hm⟩ := h.min_index V w
  obtain ⟨x,hx⟩ := h.letter p hd
  obtain ⟨z,_,hu,hl⟩ := h.price_order p
  refine ⟨V.δ w d,V.δ w d+z,p,by omega,he,hm,⟨x,by rw [hx]⟩,?_,?_,?_⟩
  · rw [pow_add]; exact hu.mul_left _
  · rw [pow_add]; exact hl.mul_left _
  apply grain_index
  rw [pow_add]
  exact (hl.mul_left _).trans (W.factor_bound A hc hr (g := p) (by omega) (by omega) hd)

end Node
end Hierarchy.Family

end STLC3
