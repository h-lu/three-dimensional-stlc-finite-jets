/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EventCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {E : Spot}

structure Trend (S D : Spot) (C : Lens V) : Prop where
  sx : 0 < C.ε → Under S.x D.x
  sy : 0 < C.ε → Under D.y S.y
  dx : C.ε < 0 → Under D.x S.x
  dy : C.ε < 0 → Under S.y D.y

lemma Trend.trans (h : S.Trend D C) (k : D.Trend E C) : S.Trend E C :=
  ⟨fun e => (h.sx e).trans (k.sx e),fun e => (k.sy e).trans (h.sy e),
    fun e => (k.dx e).trans (h.dx e),fun e => (h.dy e).trans (k.dy e)⟩

lemma Trend.equiv (h : S.Basic) (k : D.Basic) (hx : S.x ∼ₐ D.x) (hy : S.y ∼ₐ D.y) :
    S.Trend D C :=
  ⟨fun _ => .of_equiv h.xp.le hx,fun _ => .of_equiv k.yp.le hy.symm,
    fun _ => .of_equiv k.xp.le hx.symm,fun _ => .of_equiv h.yp.le hy⟩

end Spot
end FastSector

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


namespace Zone
variable (Z : h.Zone P l r) {σ : ℝ}
include Z

lemma direction (hj : h.Present l r j)
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1) (he : ρ ≤ σ) :
    (f.spot C j ρ).Trend (f.spot C j σ) C := by
  have L := Z.move.active _ hj
  have ha := L.basic _ hρ
  have hb := L.basic _ hσ
  rcases Z.move.classes j hj with hh|⟨n,hv⟩|hs
  · have hx := L.horizontal_direct hh
    have hy := (L.level hh hρ hσ).1
    exact ⟨fun h => .of_le ha.xp.le (hx.mono h.ne' hρ hσ (mul_nonneg h.le (sub_nonneg.mpr he))),
      fun _ => .of_equiv hb.yp.le hy.symm,fun h => .of_le hb.xp.le
        (hx.mono h.ne hσ hρ (mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr he))),
      fun _ => .of_equiv ha.yp.le hy⟩
  · have hx := L.vertical_fixed hv hρ hσ
    have hy := L.vertical_direct hv hρ (Z.move.level _ hj _ hρ)
    exact ⟨fun _ => .of_equiv ha.xp.le hx,fun h => .of_le hb.yp.le
        (hy.mono (neg_ne_zero.mpr h.ne') hσ hρ
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.le) (sub_nonpos.mpr he))),
      fun _ => .of_equiv hb.xp.le hx.symm,fun h => .of_le ha.yp.le
        (hy.mono (neg_ne_zero.mpr h.ne) hρ hσ (mul_nonneg (neg_nonneg.mpr h.le) (sub_nonneg.mpr he)))⟩
  have hu := L.passive hs hσ (Z.move.level _ hj _ hσ) hρ
  exact .equiv ha hb hu.2.2.1 hu.2.2.2.1

lemma between_slots (hj : h.Present l r j) (hj' : h.Present l r j') (he : j < j') :
    (f.spot C j 1).Trend (f.spot C j' 0) C := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hp (u) (hu : u ∈ Icc j j') (hl : f.Live u) : h.Present l r u :=
    ⟨hj.1.between hj'.1 hu,hl⟩
  refine live_chain (fun u v => (f.spot C u 1).Trend (f.spot C v 0) C)
    hj.2 hj'.2 he ?_ ?_
  · intro u v hu hv hL hV he hg
    have hh := (Record.links C he hg).close 0
    exact .equiv (Z.point _ (hp _ hu hL) _ h₁).toBasic (Z.point _ (hp _ hv hV) _ h₀).toBasic
      hh.radial hh.lateral
  intro u w v hu hv _ hL _ hw hx hy
  exact (hx.trans (Z.direction (hp _ ⟨hu.1.trans hw.1.le,hw.2.le.trans hv.2⟩ hL)
    h₀ h₁ zero_le_one)).trans hy

lemma trend (hj : h.Present l r j) (hj' : h.Present l r j') (he : j < j')
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Trend (f.spot C j' σ) C :=
  ((Z.direction hj hρ (right_mem_Icc.mpr zero_le_one) hρ.2).trans
    (Z.between_slots hj hj' he)).trans (Z.direction hj' (left_mem_Icc.mpr zero_le_one) hσ hσ.1)

end Zone
end Node
end Hierarchy.Family

end STLC3
