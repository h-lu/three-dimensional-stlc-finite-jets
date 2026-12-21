/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiveChain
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


structure Movement (h : f.Node a I) (C : Lens V) (l r : ℕ) : Prop where
  active : ∀ j, h.Present l r j → (f.leg C j).Active C (i j) f.baseCharge (f.slotCharge j)
  level : ∀ j, h.Present l r j → f.Level C j
  classes : ∀ j, h.Present l r j → (f.leg C j).HClass V (i j) ∨
    (∃ n, (f.leg C j).VClass V (i j) n) ∨ (f.leg C j).SClass V (i j)

end Node
end Hierarchy.Family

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

include A hc hr hp

lemma interior (hj : h.Present (l+1) (r-1) j) : f.Level C j := by
  have hb := W.bound
  have hj' := hj.extend (Nat.le_succ _) (Nat.sub_le r 1)
  obtain ⟨g,hl,hg,x,rfl⟩ := hj.group (by omega)
  rcases C.ε_ne.lt_or_gt with he|he
  · let p : Fin B := ⟨l,by omega⟩
    obtain ⟨z,hz⟩ := h.letter p P.horizontal.1
    have hh := Present.index (h := h) z (l := l) (r := r) le_rfl (by dsimp [p]; omega)
    exact P.forward W A hc hr hp he hh hj' (h.index_lt (g := p) (g' := g) hl z x).le
      (fun _ hρ => P.enter W A hc hr hp hh hz hρ)
  let p : Fin B := ⟨r-1,by omega⟩
  obtain ⟨z,hz⟩ := h.letter p P.horizontal.1
  have hh := Present.index (h := h) z (l := l) (r := r) (by dsimp [p]; omega) (by dsimp [p]; omega)
  exact P.backward W A hc hr hp he hj' hh (h.index_lt (g' := p) hg x z).le
    (fun _ hρ => P.enter W A hc hr hp hh hz hρ)

theorem movement : h.Movement C (l+1) (r-1) :=
  ⟨fun _ hj => P.active W A hc hr hp (hj.extend (Nat.le_succ _) (Nat.sub_le _ _)),
   fun _ => P.interior W A hc hr hp,
   fun _ hj => P.classified W hp (hj.extend (Nat.le_succ _) (Nat.sub_le _ _))⟩

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
