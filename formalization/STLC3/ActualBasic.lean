/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualMotion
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

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

namespace Record

lemma x (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (ρ : ℝ) :
    (f.spot C j ρ).x = V.rad (fun s => (f.segment j).q (s,ρ)) := by
  apply along_eq.mpr
  filter_upwards with s
  rw [point]
  rfl

lemma y (f : Family B D F i X univ K) (hp : C.flip = V.sy) (j : Fin n) (ρ : ℝ) :
    (f.spot C j ρ).y = V.width (fun s => (f.segment j).q (s,ρ)) := by
  apply along_eq.mpr
  filter_upwards with s
  rw [point]
  change Fan.sign C.flip * _ = _
  rw [hp]
  rfl

end Record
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
variable {A : f.Scene b α μ R k} {j' y : Fin n}
variable {Ξ : Finset Power} {hr : AxisChoice.Ready F X}


namespace SeparatedPowers
variable (P : h.SeparatedPowers V Ξ l r) (W : h.Window V l r)
    (A : f.Scene b α μ R k) (hp : C.flip = V.sy)
include P W A hp

lemma basic (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Basic := by
  have hq := hj.slice W.bound hρ
  refine ⟨(Sheet.loc_an (Record.state f C j ρ) F).comp
    (f := fun s => (s,ρ)) (analyticAt_id.prod analyticAt_const),?_,
    (Sheet.mom_an (Record.dual f C j ρ) F).comp
      (f := fun s => (s,ρ)) (analyticAt_id.prod analyticAt_const),
    Record.vertical f C j ρ,?_,?_,?_,?_⟩
  · rw [Record.point,f.segment_zero,C.read_zero]
  · rw [Record.x]
    exact W.rad_pos hq
  · rw [Record.y f hp]
    exact W.width_pos hq
  · rw [Record.x,Record.y f hp]
    exact P.narrow _ hq
  have ht := Record.height C f j ρ
  rw [Record.y f hp] at ht
  have hh := (ht.trans (W.width_bound A hq)).add (W.up_bound A hq)
  rw [sub_add_cancel] at hh
  rw [Record.x]
  exact hh

lemma motion (hj : h.Present l r j) :
    (f.leg C j).Motion (C.vector (i j)) :=
  Record.motion C hj.2 fun _ => P.basic (A := A) W hp hj

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
