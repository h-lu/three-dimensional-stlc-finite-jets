/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceSeparation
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


structure PriceBand (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) :
    Prop where
  main : ∀ j, h.Cell g l r j → ∀ ρ ∈ Icc (0:ℝ) 1,
    P.G (f.spot C j ρ) ≲ₐ h.groupCharge g*(f.spot C j ρ).x
  size : ∀ j y, h.Cell g l r j → h.Cell g l r y → ∀ ρ ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (0:ℝ) 1,
    (f.spot C j ρ).x ≲ₐ (f.spot C y σ).x

namespace Clear
variable (W : h.Clear P g l r)
include W

lemma band_before (hn : C.ε < 0) (hy : h.Cell g c r y) (hc : l ≤ c)
    (hb : f.bill y ≲ₐ h.groupCharge g*(f.spot C y 1).x)
    (hg : P.G (f.spot C y 1) ≲ₐ h.groupCharge g*(f.spot C y 1).x) :
    h.PriceBand P g l c := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hr : c ≤ r := by
    by_contra! hlt
    exact (hy.before hy hlt.le).false
  have hf := hy.extend hc le_rfl
  have hu {j} (hj : h.Cell g l c j) {ρ} (hρ : ρ ∈ Icc (0:ℝ) 1) :=
    W.follows (hj.extend le_rfl hr) hf (hj.before hy le_rfl) hρ h₁
  have hx {j} (hj : h.Cell g l c j) {ρ} (hρ : ρ ∈ Icc (0:ℝ) 1) :=
    (W.paid_radius (hj.extend le_rfl hr) hf (hj.before hy le_rfl).le hρ h₁ hb (same _)
      ).remove_left (h.group_positive g).ne'
  refine ⟨?_,fun _ _ hj hv _ hρ _ hσ => (hx hj hρ).trans ((hu hv hσ).dx hn).weak⟩
  intro j hj ρ hρ
  have hs := W.point (hj.extend le_rfl hr) hρ
  have hd := W.point hf h₁
  have ht := hu hj hρ
  have ha : P.G (f.spot C j ρ) ≲ₐ P.G (f.spot C y 1) := by
    rcases le_total 0 P.a with hp|hp
    · exact P.rising hs.toBasic hd.toBasic hp (hx hj hρ) (ht.dy hn).weak
    exact P.falling hs.toBasic hd.toBasic hp (ht.dx hn).weak (ht.dy hn).weak
  exact (ha.trans hg).trans ((ht.dx hn).weak.mul_left _)

end Clear
end Node
end Hierarchy.Family

end STLC3
