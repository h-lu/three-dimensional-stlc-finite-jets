/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation

def priceOrder (x : Value tiny) : ℝ := orderAt x

lemma priceOrder_eq {x y : Value tiny} (h : x ≍ₐ y) : priceOrder x = priceOrder y :=
  congrArg Nat.cast (orderAt_of_size h)

end Scale

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Param

lemma Rates.power_size (g : f.Rates) (j : Fin n) :
    f.slotCharge j ≍ₐ grain^(g.degree - g.lagAt j) := by
  have he : f.slotCharge j =
      scalar tiny (g.coeffAt j*f.theta j)*grain^(g.degree - g.lagAt j) := by
    rw [mul_comm,← along_const,grain,← along_pow,← along_mul,slotCharge,along_eq]
    filter_upwards [((vertical f.theta).eventually g.formula).filter_mono tiny_le,
      tiny_le self_mem_nhdsWithin] with s hs ht
    exact hs ht j
  have hn : g.coeffAt j*f.theta j ≠ 0 := by
    intro hz
    rw [hz,show scalar tiny 0 = 0 from rfl,zero_mul] at he
    exact (f.slotCharge_pos j).ne' he
  rw [he]
  exact scalar_factor hn _

lemma Rates.power_eq (g : f.Rates) (j : Fin n) : g.power j = priceOrder (f.slotCharge j) := by
  rw [priceOrder,orderAt_eq (g.power_size j)]
  rfl

lemma Scene.order_pos (A : f.Scene b α μ R k) (j : Fin n) : 0 < priceOrder (f.slotCharge j) := by
  obtain ⟨g⟩ := A.law.rates
  rw [← g.power_eq]
  exact g.power_pos _

lemma Scene.charge_order (A : f.Scene b α μ R k) (j : Fin n) :
    f.slotCharge j ≍ₐ grain^(orderAt (f.slotCharge j)) := by
  obtain ⟨g⟩ := A.law.rates
  rw [orderAt_eq (g.power_size j)]
  exact g.power_size _

end Hierarchy.Family

end STLC3
