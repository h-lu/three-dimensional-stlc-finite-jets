/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualOrientation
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

namespace SeparatedPowers
variable (P : h.SeparatedPowers V Ξ l r) (W : h.Window V l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X) (hp : C.flip = V.sy)
include P W


include A hc hp in
lemma sense (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    0 < -scalar tiny C.ε * (f.spot C j ρ).spin (C.vector (i j)) := by
  obtain ⟨c,hs⟩ := W.uniform A hc C
  obtain ⟨g,hl,hg,_⟩ := hj.group W.bound
  obtain ⟨x,hx⟩ := h.letter g P.horizontal.1
  have he := Present.index (h := h) x hl hg
  apply Scale.same_sign (hs _ he _ hρ) _ (hs _ hj _ hρ)
  rw [hx]
  exact (P.basic (A := A) W hp he hρ).reference C

include A hc hr hp in
lemma active (hj : h.Present l r j) :
    (f.leg C j).Active C (i j) f.baseCharge (f.slotCharge j) := by
  refine ⟨P.motion (A := A) W hp hj,fun ρ hρ =>
    ⟨P.basic (A := A) W hp hj hρ,hr,Window.projected A,baseCharge_le A.actual j,
    Record.paid C hj.2 hρ,W.crossing A C hj hρ,P.sense W A hc hp hj hρ,W.axis A hr hp hj hρ⟩⟩

omit P in
include hp in
lemma of_horizontal (hj : h.Present l r j)
    (hh : ∀ Q, h.Inside l r Q → V.Horizontal (i j) Q) : (f.leg C j).HClass V (i j) := by
  have hq := fun ρ hρ => hh _ (hj.slice W.bound (ρ := ρ) hρ)
  refine ⟨(hq 0 (left_mem_Icc.mpr zero_le_one)).1,?_⟩
  intro ρ hρ
  change (f.spot C j ρ).x * (f.spot C j ρ).size V (i j) ≪ₐ (f.spot C j ρ).y
  rw [Spot.size,Record.x,Record.y f hp]
  exact (hq _ hρ).2

include hp in
lemma reference (hj : h.Present l r j) (he : i j = V.ref.val) :
    (f.leg C j).HClass V (i j) :=
  of_horizontal W hp hj (he.symm ▸ P.horizontal.2)

omit P in
include hp in
lemma of_slow (hj : h.Present l r j)
    (hh : ∀ Q, h.Inside l r Q → V.Slow (i j) Q) : (f.leg C j).SClass V (i j) := by
  have hq := fun ρ hρ => hh _ (hj.slice W.bound (ρ := ρ) hρ)
  refine ⟨(hq 0 (left_mem_Icc.mpr zero_le_one)).1,?_⟩
  intro ρ hρ
  change (f.spot C j ρ).size V (i j) ≪ₐ (f.spot C j ρ).y
  rw [Spot.size,Record.x,Record.y f hp]
  exact (hq _ hρ).2

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
