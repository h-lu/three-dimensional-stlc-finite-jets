/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransverseGuard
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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A


lemma guard_from (hn : C.ε < 0) (hj : h.Play P g l r false j)
    (hx : h.Play P g l r true y) (he : y < j) : h.Guard P g j := by
  obtain ⟨z,w,_,hz,J,hw,hg⟩ := hj.enter hx he
  have ha := W.turn_out A hz.cell J.start.cell hz.mem J.start.mem hw hg
  exact W.forward_guard A hn J fun _ hρ =>
    (W.phase A J.start.cell J.start.mem).forward_bound hn
      (ha.v_bound (W.charge hz.cell).1) hρ

lemma guard_to (hn : 0 < C.ε) (hj : h.Play P g l r false j)
    (hx : h.Play P g l r true y) (he : j < y) : h.Guard P g j := by
  obtain ⟨w,z,_,hz,J,hw,hg⟩ := hj.leave hx he
  have ha := W.turn_in A J.stop.cell hz.cell J.stop.mem hz.mem hw hg
  exact W.backward_guard A hn J fun _ hρ =>
    (W.phase A J.stop.cell J.stop.mem).backward_bound hn
      (ha.v_bound (W.charge hz.cell).1) hρ

theorem guard (hj : h.Centered P g l r false j) : h.Guard P g j := by
  rcases C.ε_ne.lt_or_gt with hn|hn
  · obtain ⟨x,hx,he⟩ := hj.earlier
    exact W.guard_from A hn hj.toPlay hx he
  obtain ⟨x,hx,he⟩ := hj.later
  exact W.guard_to A hn hj.toPlay hx he

theorem portion (hj : h.Centered P g l r false j)
    (hρ : ρ ∈ Icc (0:ℝ) 1) {M : Value tiny}
    (hg : P.G (f.spot C j ρ) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j ρ).x ≲ₐ M)
    (ht : f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≲ₐ M) :
    (f.spot C j ρ).mass ≲ₐ M ∧ (f.spot C j ρ).Q C -
      (scalar tiny (P.B (i j))*P.G (f.spot C j ρ) + f.slotCharge j*C.l₀ (i j) (f.spot C j ρ)) ≪ₐ M :=
  ⟨(W.guard A hj _ hρ).control M hg hr ht,(W.guard A hj _ hρ).q_formula hg hr ht⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
