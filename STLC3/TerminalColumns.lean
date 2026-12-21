/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnOrders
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

variable {y z : Fin n} {M d₁ d₂ : Value tiny} {P : FastSector.Pattern C}

structure Column (f : Family B D F i X univ K) (C : Lens V) (j y : Fin n)
    (d₁ : Value tiny) : Prop where
  x : d₁*f.colX C j y - d₁*(f.spot C j 1).vx (C.vector (i y)) ≪ₐ (f.spot C j 1).x
  y' : d₁*f.colY C j y - d₁*(f.spot C j 1).vy (C.vector (i y)) ≪ₐ (f.spot C j 1).y

lemma column_of_price (hs : (f.spot C j 1).Basic)
    (hp : f.slotCharge y*d₁ ≲ₐ (f.spot C j 1).y)
    (hx : d₁ * (f.pullX C j y - (f.spot C j 1).vx (C.vector (i y))) ≪ₐ (f.spot C j 1).x)
    (hy : d₁ * (f.pullY C j y - (f.spot C j 1).vy (C.vector (i y))) ≪ₐ (f.spot C j 1).y) :
    f.Column C j y d₁ := by
  constructor
  · rw [colX,← mul_sub,add_sub_right_comm,mul_add,← mul_assoc d₁ (f.slotCharge _),mul_comm d₁ (f.slotCharge _)]
    exact hx.add ((hp.mul_small (f.vertX_small _ _)).trans hs.narrow.weak)
  rw [colY,← mul_sub,add_sub_right_comm,mul_add,← mul_assoc d₁ (f.slotCharge _),mul_comm d₁ (f.slotCharge _)]
  exact hy.add (hp.mul_small (f.vertY_small _ _))

theorem Transported.columns (ht : f.Transported C j j' d₁ d₂ M)
    (hs : (f.spot C j 1).Basic) (hy : M ≲ₐ (f.spot C j 1).y)
    (hp : f.slotCharge j*d₁ ≲ₐ M) (hq : f.slotCharge j'*d₂ ≲ₐ M) :
    f.Column C j j d₁ ∧ f.Column C j j' d₂ := by
  refine ⟨column_of_price hs (hp.trans hy) ?_ ?_,column_of_price hs (hq.trans hy) ht.x ht.y⟩
  · rw [(f.pull_first C j).1,sub_self,mul_zero]
    exact no_cost _
  rw [(f.pull_first C j).2,sub_self,mul_zero]
  exact no_cost _

lemma ray_equiv (hs : (f.spot C j 1).Basic) (hp : f.bill j ≲ₐ (f.spot C j 1).y) :
    f.rayX C j ∼ₐ scalar tiny (f.spot C j 1).ordX*(f.spot C j 1).x ∧
    f.rayY C j ∼ₐ scalar tiny (f.spot C j 1).ordY*(f.spot C j 1).y :=
  ⟨hs.xr.2.1.perturb ((hp.mul_small (f.vertX_small _ _)).trans (hs.narrow.weak.trans
    (scalar_factor hs.xr.1.ne' _).2)), hs.yr.2.1.perturb
    ((hp.mul_small (f.vertY_small _ _)).trans (scalar_factor hs.yr.1.ne' _).2)⟩

end Hierarchy.Family

end STLC3
