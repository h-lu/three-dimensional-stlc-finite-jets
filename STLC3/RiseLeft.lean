/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseBounds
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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

namespace Increase
variable (W : h.Increase P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W

include A

lemma left_strong (U : h.Reads g J)
    (hd : (amountAt f C x) ≪ₐ J.scale (f.spot C x 1) (f.slotCharge x)) :
    J.scale (f.spot C x 1) (f.slotCharge x) ≲ₐ J.amount (f.spot C x 1) := by
  have ht := W.prior_cost A U (W.size A J)
  by_contra hn
  have hh := ht.add ((Faint.abs_left.mpr (smaller hn)).add hd)
  exact unit_of_ne (J.positive (W.initial A)).ne' hh

lemma left_positive (U : h.Reads g J) (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (hn : M ≲ₐ J.amount (f.spot C x 1)) (hd : (amountAt f C x) ≪ₐ M) :
    0 < J.amount (f.spot C x 1) := by
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have he := (W.end_bound A U hs).2
  have hh := W.connection A U U' hs (W.prior_cost A U hs) he
  change J.amount (f.spot C x 1)+(amountAt f C x)-(L₀.amount (f.spot C z 0)+(entryAt f C z)) ≪ₐ M at hh
  have hr : (L₀.amount (f.spot C z 0)+(entryAt f C z)) ∼ₐ J.amount (f.spot C x 1) := by
    have ht : J.amount (f.spot C x 1)-(L₀.amount (f.spot C z 0)+(entryAt f C z)) ≪ₐ M := by
      convert hh.sub hd using 1
      ring
    exact ht.reverse.trans hn
  exact hr.symm.pos (add_pos (W.positive_end A U').1 (W.e_pos A))

lemma left_bound (U : h.Reads g J) : J.Size (f.spot C x 1) (f.slotCharge x) (amountAt f C x) := by
  apply (W.size A J).trans
  by_contra hn
  have hs := W.size A J
  have hm := smaller hn
  have hh := W.left_strong A U hm
  have h₁ := W.initial A
  have ha := W.positive_power A U hs hh (J.positive h₁).ne'
  have hp := W.left_positive A U hs hh hm
  have hv := (W.estimate A U hs).2.drop (Spot.radial_pos h₁.toReport W.zone.valid
    W.start.mem (f.slotCharge_pos _) (A.order_pos _)).le
  have ht := (Spot.slope_size h₁.toBasic (A.order_pos x) C (i x)).1.faint hm
  have hc : 0 < (J.a:ℝ) := by exact_mod_cast ha
  have hr := hv.small (mul_pos (scalar_pos.mpr hc) hp).le ht (same _)
  exact hr.not_ge (J.positive h₁).ne' (hh.trans (scalar_factor hc.ne' _).2)

end Increase
end Node
end Hierarchy.Family

end STLC3
