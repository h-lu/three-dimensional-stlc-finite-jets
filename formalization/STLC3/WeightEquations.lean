/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GrainOrder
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
variable {x y : Value tiny} {t s : ℝ}

lemma HasOrder.bound (h : HasOrder x t) (g : HasOrder y s) (he : s ≤ t) : x ≲ₐ y := by
  obtain ⟨m,n,hh,rfl⟩ := h
  obtain ⟨a,b,hg,rfl⟩ := g
  have ht : a+n ≤ m+b := by
    exact_mod_cast (show (a:ℝ)+n ≤ (m:ℝ)+b by linarith)
  have hv := grain_below ht
  rw [pow_add,pow_add] at hv
  have hu := ((hh.1.mul_right _).trans hv).trans (hg.2.mul_right _)
  rw [mul_right_comm x] at hu
  exact (hu.cancel (pow_ne_zero _ grain_pos.ne')).cancel (pow_ne_zero _ grain_pos.ne')

lemma HasOrder.faint (h : HasOrder x t) (g : HasOrder y s) (he : s < t) : x ≪ₐ y :=
  smaller fun hh => he.not_ge (g.ge h hh)

lemma HasOrder.gt (h : HasOrder x t) (g : HasOrder y s) (he : x ≪ₐ y) : s < t :=
  lt_of_not_ge fun hh => he.not_ge g.ne (g.bound h hh)

lemma HasOrder.iff (h : HasOrder x t) (g : HasOrder y s) : x ≍ₐ y ↔ t = s :=
  ⟨h.eq g,fun he => ⟨h.bound g he.ge,g.bound h he.le⟩⟩

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}


lemma Basic.x_order (h : S.Basic) : HasOrder S.x S.ordX := .of_pow h.xr.2.2
lemma Basic.y_order (h : S.Basic) : HasOrder S.y S.ordY := .of_pow h.yr.2.2

lemma Basic.profile_order (h : S.Basic) (hp : P.key ≠ 0) :
    HasOrder (P.G S) ((P.a:ℝ)*S.ordX+P.b*S.ordY) := by
  have he := ((h.x_order.pow P.key.1).mul (h.y_order.pow P.b)).div (h.x_order.pow V.cap)
  rw [Pattern.G,ite_eq_right hp,Pattern.a,ite_eq_right hp]
  push_cast
  convert he using 1
  · rfl
  ring

lemma Basic.l_order (h : S.Basic) (hv : P.Valid) (hi : (i,false) ∈ P.roles) :
    HasOrder (C.l₀ i S) (S.ordY-V.height i*S.ordX) :=
  (h.y_order.div (h.x_order.pow _)).congr (hv.l_size hi S)

lemma Basic.orderL (h : S.Basic) (hv : P.Valid) (hi : (i,false) ∈ P.roles)
    (hp : P.key ≠ 0) (ht : HasOrder T (priceOrder T)) (he : T*C.l₀ i S ≍ₐ P.G S) :
    priceOrder T = ((P.a:ℝ)+V.height i)*S.ordX+(P.b-1:ℝ)*S.ordY := by
  have hu := (ht.mul (h.l_order hv hi)).eq (h.profile_order hp) he
  linarith

lemma Basic.orderR (h : S.Basic) (hp : P.key ≠ 0)
    (ht : HasOrder T (priceOrder T)) (he : T*S.x ≍ₐ P.G S) :
    priceOrder T = ((P.a:ℝ)-1)*S.ordX+P.b*S.ordY := by
  have hu := (ht.mul h.x_order).eq (h.profile_order hp) he
  linarith

end Spot
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}


lemma Scene.slot_order (A : f.Scene b α μ R k) (j : Fin n) :
    HasOrder (f.slotCharge j) (priceOrder (f.slotCharge j)) :=
  HasOrder.of_pow (A.charge_order j)
end Hierarchy.Family

end STLC3
