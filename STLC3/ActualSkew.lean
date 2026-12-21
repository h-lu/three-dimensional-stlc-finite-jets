/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualBracket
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


lemma skew (hj : f.Adjoins j j') :
    along tiny (fun s => f.skew s j j') =
      (f.spot C j 1).bracket (C.vector (i j)) (C.vector (i j')) := by
  rw [chart_bracket,along_eq]
  have ht := limit f j 1
  have ht' := C.coordinates.toChart.continuousAt.tendsto
  rw [C.χ_zero] at ht'
  filter_upwards [ht.eventually C.coordinates.near,hj.skew_eq.filter_mono tiny_le,
    ht.eventually (C.relates (i j)).eq.eventually_nhds,ht.eventually (C.relates (i j')).eq.eventually_nhds,
    ht.eventually (show AnalyticAt ℝ (X.vertex (i j)) 0 from X.velocity_analytic _).eventually_analyticAt,
    ht.eventually (show AnalyticAt ℝ (X.vertex (i j')) 0 from X.velocity_analytic _).eventually_analyticAt,
    (ht'.comp ht).eventually (C.field_an (i j)).eventually_analyticAt,
    (ht'.comp ht).eventually (C.field_an (i j')).eventually_analyticAt]
    with s hc hh hp hq hd he hv hw
  have ha := ad_related hd he hv hw ⟨hc.toChart,hp⟩ ⟨hc.toChart,hq⟩ 1
  rw [ad_succ,ad_succ,ad_zero,ad_zero] at ha
  simp only [record,Sheet.payment,Sheet.convertSheet,one_smul,hc.pair ha]
  rw [f.last_state,f.last_dual]
  exact hh

lemma connects (hj : f.Adjoins j j') (d : Label m) :
    (f.spot C j 1).pay (C.vector d) = (f.spot C j' 0).pay (C.vector d) := by
  rw [pair_field,pair_field,along_eq]
  filter_upwards [(f.common_endpoint _ hj.lt hj.gap).filter_mono tiny_le] with s hs
  rw [hs.1,hs.2]

lemma paid_right (hj : f.Adjoins j j') :
    (f.spot C j 1).pay (C.vector (i j')) = -f.slotCharge j' := by
  rw [connects C hj]
  exact paid C hj.next (left_mem_Icc.mpr zero_le_one)

end Record
end Hierarchy.Family

end STLC3
