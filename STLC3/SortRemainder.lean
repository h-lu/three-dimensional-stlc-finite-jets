/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortSide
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

namespace Comparison
variable (W : h.Comparison P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W

include A

lemma right_faint (ha : P.a < 0) (hc : (P.B (i x)) ≠ 0) (hk : (P.B (i z)) = 0)
    (hg : (P.G (f.spot C x 1)) ≲ₐ (amountAt f C x)) (U : h.Reads g L₀) :
    L₀.amount (f.spot C z 0) ≪ₐ (P.G (f.spot C x 1)) := by
  have hv := W.initial A
  have hu := W.final A
  have hh := L₀.smaller (U.point W.bound W.left.cell (right_mem_Icc.mpr zero_le_one))
    hv.toReport W.right.mem hk
  by_cases hn : L₀.amount (f.spot C z 0) = 0
  · rw [hn]
    exact no_cost _
  rcases le_or_gt 0 L₀.a with hb|hb
  · have hs := (L₀.other_order hv.toBasic hn).gt (hv.profile_order W.nonzero) hh
    apply (L₀.order hu hn).faint (hv.profile_order W.nonzero)
    rw [Individual.degree] at hs ⊢
    rw [← Spot.ordY_eq (W.passage_level A).size]
    exact hs.trans_le (add_le_add_left
      (mul_le_mul_of_nonneg_left (hu.x_order.ge hv.x_order W.decreasing.weak)
        (show (0:ℝ) ≤ L₀.a by exact_mod_cast hb)) _)
  exact (L₀.order hu hn).faint (hv.profile_order W.nonzero)
    (W.side_degree A ha hc (fun _ => W.large_pressure A hg) hb
      ((L₀.other_order hv.toBasic hn).gt (hv.profile_order W.nonzero) hh))

lemma left_scale (hg : (P.G (f.spot C x 1)) ≲ₐ (amountAt f C x)) (he : (entryAt f C z) ≪ₐ (amountAt f C x))
    (ha : P.a < 0) (hc : (P.B (i x)) ≠ 0) (hk : (P.B (i z)) = 0) :
    (amountAt f C x) ≍ₐ (P.G (f.spot C x 1)) ∧ 1 < P.b := by
  obtain ⟨J,U⟩ := W.term (i x)
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have hs := W.large_size A U hg (same _)
  have hh := (W.right_faint A ha hc hk hg U').trans hg
  have ht := W.connection A U U' hs (W.radius A hg (same _)) he.weak
  have hu : J.amount (f.spot C x 1)+(amountAt f C x) ≪ₐ (amountAt f C x) := by
    change J.amount (f.spot C x 1)+(amountAt f C x)-(L₀.amount (f.spot C z 0)+(entryAt f C z)) ≪ₐ (amountAt f C x) at ht
    simpa only [sub_add_cancel] using ht.add (hh.add he)
  have hd : (amountAt f C x) ≲ₐ (P.G (f.spot C x 1)) := by
    by_contra hn
    have hf := ((W.large U).bound (W.initial A).toReport W.left.mem).faint (smaller hn)
    exact unit_of_ne (W.d_pos A).ne' (by simpa using hu.sub hf)
  refine ⟨⟨hd,hg⟩,lt_of_le_of_ne W.degree ?_⟩
  intro hb
  exact (W.d_linear A hb.symm hd).not_ge W.gl_pos.ne' hg

end Comparison
end Node
end Hierarchy.Family

end STLC3
