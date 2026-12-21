/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeStarts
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

variable {N a b : Value tiny} {E : Spot}

lemma Reads.small (h : S.Reads P R r) (hg : P.G S ≪ₐ R) : S.Q C ≪ₐ R :=
  h.resume (Faint.unit_mul (scalar_size _ _) hg)

lemma Steady.flat (h : S.Steady D P R) (hs : S.Reads P R r) (hb : 0 < P.b)
    (hg : P.G S ≪ₐ R) (hg' : P.G D ≪ₐ R) : S.P C - D.P C ≪ₐ R := by
  have hq := (hs.small hg).sub ((h.carry r hs).small hg')
  have hh := h.balance
  rw [Spot.balance,Spot.balance,add_sub_add_comm,← mul_sub,← mul_sub,← sub_neg_eq_add] at hh
  have hu := hh.resume (Faint.neg_left.mpr (Faint.unit_mul P.cx hq))
  exact (scalar_factor (Nat.cast_pos.mpr hb : (0:ℝ) < P.b).ne' _).2.faint hu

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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn
variable (hp : P.key ≠ 0) {x z : Fin n} {σ : ℝ}
variable (U : h.Free P g l r)
include U

include hp in
lemma selected_start (hj : h.Centered P g l r false j) (hs : h.Selected j) :
    h.groupCharge g*(f.spot C j 0).x ≲ₐ P.G (f.spot C j 0) := by
  by_contra he'
  have hg := smaller he'
  obtain ⟨y,z,hy,hz,J,he,hh⟩ := hj.stop
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have w := W.turn_in A hy.cell hz.cell hy.mem hz.mem he hh
  have hx := W.v_fixed A J h₀ h₁
  have hg' := (W.v_down A hn J h₁).weak.faint hg
  have hu := W.steady_thread A D₀ ha hk hn U hj hy J hg.weak (same _)
  have hm := hu.flat (W.reads A D₀ ha hk hn U hj h₀ hg.weak (same _))
    (ha.degree W.zone.valid hp) hg hg'
  have hf : (f.spot C j 0).FlatMove (f.spot C y 1) C (h.groupCharge g) :=
    ⟨hx,hm.trans (hx.upper.mul_left _)⟩
  have hr := (W.radius_cost hz (f.spot C j 0)).2
  have ht := (W.radius_cost hz (f.spot C y 1)).2
  have hd := hg'.trans (hx.upper.mul_left _)
  have hb := W.outward A D₀ ha hk hn hy h₁ hd.weak (same _)
  have hw := w.lateral_price ha hd.weak (W.radius_cost hz _).1 hb
  have hv := W.charged A hj.cell hj.mem h₀
  exact hv.no_later hz.mem hk (f.slot_spread (J.order.trans_lt he))
    ((W.charge hj.cell).1.trans (W.charge hz.cell).2)
    ((W.outbound A D₀ ha hk hn hj h₀ hg.weak (same _)).1.trans hr)
    (hg.trans hr) (hf.pay (hw.trans ht) hr)
    (hs.test A C (W.zone.members _ hz.mem) (hv.toReport.distinct hz.mem hj.mem))

end Clear
end Node
end Hierarchy.Family

end STLC3
