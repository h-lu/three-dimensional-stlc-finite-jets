/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardSum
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

namespace Sorting
variable (W : h.Sorting P g l r L Δ) (A : f.Scene b α μ R k)
include W A

lemma terminal_floor (hu : P.Uniform) (J : h.Complete P g l r false x j j' z)
    (ha : (P.a:ℝ)*P.B (i j') < 0) :
    scalar tiny (P.minimum L (i j'))*P.G (f.spot C j' 1) ≤ amountAt f C j' := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hd := W.charged A J.path.stop.cell J.path.stop.mem h₁
  have hG := P.positive W.nonzero hd.toBasic
  have hT : 0 < amountAt f C j' := mul_pos hd.pos hd.positive
  have hh := hu J.path.start.mem J.path.stop.mem
  have ha₀ : (P.a:ℝ)*P.B (i j) < 0 := by rwa [hh]
  have he := W.entry_floor A J.left J.path.start J.before J.first ha₀
  rw [hh] at he
  by_contra! hn
  have ht : amountAt f C j' ≲ₐ P.G (f.spot C j' 1) :=
    (below hT.le hn.le).trans ((scalar_size _ _).bounded _)
  obtain ⟨hg,hm⟩ := W.radial_conservation A hu J ha₀ ht
  let c := threshold L (-((P.a:ℝ)*P.B (i j')))
  have hc : 0 < c := threshold_pos _ (neg_pos.mpr ha)
  have hf : Slack (scalar tiny c*P.G (f.spot C j' 1)) (amountAt f C j)
      (P.G (f.spot C j' 1)) :=
    ((Slack.of_error (hg.error.reverse.scaled_sub (scalar_size _ c))).trans
      (Slack.of_le he _)).trans ((W.rising_fee A J.path.start).2.scale hm)
  rcases J.path.order.eq_or_lt with rfl|hl
  · have hw := (hf.trans (Slack.of_le hn.le _)).scalar_le_of hG
    rw [FastSector.Pattern.minimum,abs_of_neg ha] at hw
    exact (half_lt_self hc).not_ge hw
  have hs := (W.linked_fees A hu J.start J.stop J.path hl).1
  have hn' := (W.v_rise A W.neg J.path h₁ h₁ (fun _ => le_rfl)).2
  exact hc.not_ge ((hf.trans (Slack.le_zero (hs.trans hn'.weak))).scalar_sign hG)

end Sorting
end Node
end Hierarchy.Family

end STLC3
