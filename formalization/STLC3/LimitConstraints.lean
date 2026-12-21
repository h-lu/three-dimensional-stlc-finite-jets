/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LimitLinks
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

namespace Magnitude
variable (M : h.Magnitude C w l r A₀ L) (P : h.Fare V w l r t A₀ p)
    (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k)
include M P W A

lemma pay_iff (hj : h.Present l r j) (D₀ : C.Model w t L (i j)) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (limiting f C w t L j).pay D₀.limit ρ = 0 ↔
      V.factor w (i j) * f.slotCharge j ≪ₐ grain^L := by
  rw [limiting,(M.normalized P W A hj).pay_iff D₀ hρ,Record.payment C hj.2 hρ,
    mul_neg,Faint.neg_left]

lemma unpriced (hj : h.Present l p.val j) (D₀ : C.Model w t L (i j))
    (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (limiting f C w t L j).pay D₀.limit ρ = 0 := by
  have hr : p.val ≤ r := by rw [P.last]; omega
  have hi : h.Present l r j := ⟨⟨hj.1.1,hj.1.2.trans_le
    (edge_mono f a (Nat.mul_le_mul_right B hr))⟩,hj.2⟩
  exact (M.pay_iff P W A hi D₀ hρ).mpr ((P.unpriced hj).trans (grain_below M.cost))

lemma euler (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) (ht : t = 0) :
    let D := limiting f C w t L j
    (D.q ρ).1 * (D.p ρ).1 + w.ratio w.y * (D.q ρ).2.1 * (D.p ρ).2.1 +
      w.ratio L * (D.q ρ).2.2 = 0 := by
  subst t
  exact (M.normalized P W A hj).radial_laws hρ (Record.state f C j ρ)
    (by simpa using M.small P A hj hρ) _

lemma covariant (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hz : (limiting f C w t L j).p ρ = (0,0,1)) :
    w.R * arc ((f.record C j).P F) ρ ≪ₐ grain^L ∧
      w.S * arc ((f.record C j).Q F) ρ ≪ₐ grain^L := by
  have hn := M.normalized P W A hj
  have hx := ((hn.p.zero_iff hρ).mpr (congrArg Prod.fst hz)).mul_left w.R
  have hy := ((hn.q.zero_iff hρ).mpr (congrArg (fun z : MonotoneChart.Space => z.2.1) hz)).mul_left w.S
  rw [PlaneWeight.R,← pow_add,Nat.add_sub_of_le (w.sorted.trans M.width)] at hx
  rw [PlaneWeight.S,← pow_add,Nat.add_sub_of_le M.width] at hy
  exact ⟨hx,hy⟩

end Magnitude
end Node
end Hierarchy.Family

end STLC3
