/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlatCharge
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

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i false M T)
include L

lemma short_time (he : T*C.l₀ i (D.spot 0) ∼ₐ T*C.l₀ i (D.spot 1)) :
    D.time ≪ₐ C.l₀ i (D.spot 1) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hv := L.charged _ h₁
  have hp : 0 < T*C.l₀ i (D.spot 1) := mul_pos hv.pos hv.positive
  rw [Pattern.fee_ratio] at hp
  have hn := (mul_ne_zero_iff.mp hp.ne').1
  rw [Pattern.fee_ratio,Pattern.fee_ratio] at he
  have hb := (Pattern.fee_compare C i T (L.fix_x h₁ h₀)).mul_right (D.spot 0).y
  have hh := hb.trans he
  rw [mul_comm,mul_comm _ (D.spot 1).y] at hh
  have hy := (hh.cancel hn).error.reverse
  have hd := L.vertical_time L.vclass h₁ (L.low _ h₁) h₁
  have ht := (scalar_factor (C.side_lead L.valid.ready L.vclass.1).1
    ((D.spot 1).x^V.height i)).2
  exact (((ht.mul_left _).trans hd.lower).faint hy).into_ratio
    (pow_ne_zero _ hv.xp.ne') |>.trans (L.valid.l_size L.member _).2

end Phase
end Leg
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

include hp in
lemma short_event (J : h.Complete P g l r false x j j' z)
    (hs : (f.spot C j 0).FullProfile P (h.groupCharge g) M)
    (hd : (f.spot C j' 1).FullProfile P (h.groupCharge g) M)
    (hy : h.Event P g l r y) (he : y ∈ Icc j j') : f.span y ≪ₐ eventSize f C y := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := W.profile_between A hn J.path hs hd hy.toPlay he h₁
  have hh := W.flat_charge A D₀ ha hk hn hp J hs hd hy.toPlay he
  rw [← Record.time_eq C f y]
  exact (W.phase A hy.cell hy.mem).short_time (hh.trans (hu.main.2.trans hy.level.1))

end Clear
end Node
end Hierarchy.Family

end STLC3
