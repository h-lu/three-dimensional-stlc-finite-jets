/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrozenBracket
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

open Visit Sheet
namespace Record
variable (C : Lens V)


lemma planar (f : Family B D F i X univ K) (j : Fin n) (ρ : ℝ) :
    Tendsto (f.spot C j ρ).q (tiny : Filter ℝ) (𝓝 0) := by
  simp_rw [show (f.spot C j ρ).q = _ from funext (point C f j ρ)]
  exact C.read_limit.comp (limit f j ρ)

lemma pair_field (f : Family B D F i X univ K) (j : Fin n) (ρ : ℝ) (d : Label m) :
    (f.spot C j ρ).pay (C.vector d) = along tiny fun s =>
      (f.segment j).p (s,ρ) (X.vertex d ((f.segment j).q (s,ρ))) := by
  apply along_eq.mpr
  filter_upwards [(limit f j ρ).eventually C.coordinates.near,
    (limit f j ρ).eventually (C.relates d).eq.eventually_nhds] with s hc hr
  have he : Relates C.χ ((f.segment j).q (s,ρ)) (X.vertex d) (C.field d) := ⟨hc.toChart,hr⟩
  have ht : (f.record C j).payment (C.field d) (s,ρ) =
      (f.segment j).p (s,ρ) (X.vertex d ((f.segment j).q (s,ρ))) := by
    simp only [record,Sheet.payment,Sheet.convertSheet,one_smul,hc.pair he]
  exact (Sheet.pay3 F ((f.record C j).p (s,ρ))
    (C.vector d ((f.record C j).loc F (s,ρ)))).symm.trans ht

lemma chart_bracket (f : Family B D F i X univ K) (j : Fin n) (ρ : ℝ) (d e : Label m) :
    (f.spot C j ρ).bracket (C.vector d) (C.vector e) = along tiny fun s =>
      (f.record C j).payment (VectorField.lieBracket ℝ (C.field d) (C.field e)) (s,ρ) := by
  apply along_eq.mpr
  filter_upwards [(planar C f j ρ).eventually (C.vector_an d).eventually_analyticAt,
    (planar C f j ρ).eventually (C.vector_an e).eventually_analyticAt] with s hd he
  let A := f.record C j
  let q := A.loc F (s,ρ)
  change _ = A.p (s,ρ) (VectorField.lieBracket ℝ (C.field d) (C.field e) (A.q (s,ρ)))
  have hh (a : Label m) : C.field a (A.q (s,ρ)) = Box.axes F (C.vector a q) := rfl
  rw [VectorField.lieBracket,hh,hh,field_d (A := A) (z := (s,ρ)) he,
    field_d (A := A) (z := (s,ρ)) hd,map_sub,pay3,pay3]
  rfl

end Record
end Hierarchy.Family

end STLC3
