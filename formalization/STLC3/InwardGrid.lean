/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadiusDivision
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
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {σ : ℝ} {Δ : Finset ℝ}


def Grid (h : f.Node a I) (C : Lens V) (g : Fin B) (l r L : ℕ) : Prop :=
  ∀ j j', h.Cell g l r j → h.Cell g l r j' → j < j' →
  ∀ ρ ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (0:ℝ) 1,
  (f.spot C j' σ).ordX ≤ priceOrder (h.groupCharge g) →
  (L:ℝ)^2*((f.spot C j' σ).ordX-(f.spot C j ρ).ordX) < priceOrder (h.groupCharge g)

lemma Grid.shrink (U : h.Grid C g l r L) (hl : l ≤ c) (hr : e ≤ r) : h.Grid C g c e L :=
  fun _ _ hj hj' => U _ _ (hj.extend hl hr) (hj'.extend hl hr)

theorem Inward.grid (W : h.Inward P g l r) (A : f.Scene b α μ R k)
    (hs : l+spaced (L^2+1) N ≤ r) :
    ∃ c, l ≤ c ∧ c+N ≤ r ∧ h.Grid C g c (c+N) L := by
  let p := priceOrder (h.groupCharge g)
  let X (j : Fin n) (ρ : ℝ) := (L:ℝ)^2*(f.spot C j ρ).ordX
  let Cross (c d : ℕ) := ∃ (j j' : Fin n) (ρ σ : ℝ), h.Cell g c (c+N) j ∧
    h.Cell g c (c+N) j' ∧ ρ ∈ Icc (0:ℝ) 1 ∧ σ ∈ Icc (0:ℝ) 1 ∧ X j ρ < d*p ∧ d*p ≤ X j' σ
  have hd (c e) (hl : l ≤ c) (hm : c+N < e) (hr : e+N ≤ r)
      (d) (hc : Cross c d) (he : Cross e d) : False := by
    obtain ⟨_,x,_,ρ,_,hx,_,hρ,_,ht⟩ := hc
    obtain ⟨y,_,σ,_,hy,_,hσ,_,hu,_⟩ := he
    have hx' := hx.extend hl (show c+N ≤ r by omega)
    have hy' := hy.extend (show l ≤ e by omega) hr
    have hh := (W.follows hx' hy' (hx.before hy hm.le) hρ hσ).dx W.neg
    have hq := (W.point hy' hσ).toBasic.x_order.ge (W.point hx' hρ).toBasic.x_order hh.weak
    exact hu.not_ge (ht.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
  obtain ⟨c,hl,hr,hc⟩ := spaced_avoid (Finset.range (L^2+1)) (Finset.card_range _).le N hs Cross hd
  refine ⟨c,hl,hr,?_⟩
  intro j j' hj hj' he ρ hρ σ hσ ht
  have hu := hj.extend hl hr
  by_contra! hn
  obtain ⟨d,hd,hx,hy⟩ := radius_division (W.point hu hρ).toBasic.xr.1
    ((hu.present W.bound).group_order A).2 ht hn
  exact hc d ⟨j,j',ρ,σ,hj,hj',hρ,hσ,hx,hy⟩ (Finset.mem_range.mpr (by omega))

end Node
end Hierarchy.Family

end STLC3
