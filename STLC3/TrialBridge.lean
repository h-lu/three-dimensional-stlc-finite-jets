/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialThread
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

namespace Passage
variable (W : h.Passage P g l r x j j' z) (A : f.Scene b α μ R k)
    {J : Individual C (i x)} {L₀ : Individual C (i z)}
include W

variable {Φ Ψ : Knobs → Space}
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ grain^L)
    (hy : grain^L ≲ₐ (f.spot C x 1).y)
include A ht hy

lemma reset (U : h.Reads g J)
    (hs : J.Size (f.spot C x 1) (f.slotCharge x) (grain^L))
    (hf : AnalyticAt ℝ (fun v => (Φ v).1) 0) (hz : (Φ 0).1 = 0)
    {r₀ : Knobs → ℝ} (hr : AnalyticAt ℝ r₀ 0) (hr₀ : r₀ 0 = 0) :
    f.Passes C L x z Φ (fun v => (r₀ v,(Φ v).2)) := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hi := (W.initial A).toBasic
  have ha := W.pass_gap (Φ := Φ) A W.neg W.left.cell W.start.cell W.start_gap
    (W.hold A U hs ht) hy
  have hb := (W.enter A U hs ht).finish
  have hd := W.complete.before.trans_le W.complete.path.order
  have hq : f.Passes C L x j' Φ Φ ∧ (f.spot C j' 0).Holding (grain^L) := by
    rcases W.complete.path.order.eq_or_lt with h|h
    · rw [← h]; exact ⟨ha,hb⟩
    obtain ⟨hj,hk⟩ := W.reset_step A ht hy (Φ := Φ) W.start le_rfl hb hf hz
    obtain ⟨hu,hv⟩ := W.reset_path A ht hy h hf hz hk
    exact ⟨ha.join hj hu W.start.cell.2 ⟨W.complete.before,h⟩ hi,hv⟩
  obtain ⟨hj,hk⟩ := W.reset_step A ht hy (Φ := Φ) W.stop W.complete.path.order hq.2 hr hr₀
  have hw := hy.trans ((W.follows W.left.cell W.stop.cell hd h₁ h₁).dy W.neg).weak
  exact hq.1.join hj (W.pass_gap A W.neg W.stop.cell W.right.cell W.end_gap hk hw)
    W.stop.cell.2 ⟨hd,W.complete.after⟩ hi

end Passage
end Node
end Hierarchy.Family

end STLC3
