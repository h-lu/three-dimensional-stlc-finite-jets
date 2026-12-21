/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialPrice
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

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {Φ : Knobs → Space} {w : PlaneWeight} {J : Individual C (i j)}
    {P : FastSector.Pattern C}
open Lens.Model

lemma Retime.horizontal (hn : C.ε < 0)
    (H₀ : (f.leg C j).Phase P (i j) true f.baseCharge (f.slotCharge j))
    (Z : (f.spot C j 0).Zoom w L) (hj : J.Leads (f.spot C j 0))
    (hs : (f.spot C j 0).Holding (grain^L))
    (hc : f.slotCharge j*(f.spot C j 0).x ≪ₐ grain^L)
    (U : (f.spot C j 0).Shifted L Φ) {r : Knobs → ℝ} (hr : AnalyticAt ℝ r 0)
    (hr₀ : r 0 = 0) :
    ∃ U' : (f.spot C j 1).Shifted L (fun v => (r v,(Φ v).2)),
      Nonempty (f.Retime j L (U.state C) (U'.state C)) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ha := H₀.charged _ h₀
  have hh := H₀.radial_class
  have he := (H₀.point _ h₀).level_rate hh.1 (hh.2 _ h₀)
  obtain ⟨A,hA⟩ := Z.radial ha hj (ha.individual_trace he.1 hs.row hs.col hs.level hc)
  have hi := (ha.horizontal ha.member).index ha.toBasic Z.fits
  have hd : 0 < V.δ w (i j) := hi.symm ▸ w.positive
  have hu : f.span j ≲ₐ grain^(V.δ w (i j)) := by
    rw [← Record.time_eq C,hi]
    exact (H₀.time_bound hh.1 (fun _ hv => H₀.radius_step hn hv)).trans Z.fits.1.1
  obtain ⟨t,ht,hc'⟩ := Spot.coefficient (component f.dur_analytic j) hu
  obtain ⟨B₁,hB⟩ := hA.global hd (Z.q 0) (t 0)
  have hz : C.U (i j) ≠ 0 := (mul_ne_zero_iff.mp (H₀.horizontal_speed hh).1.ne').2
  obtain ⟨e,U',he,h₀',hb,hu'⟩ := Z.set_radius U ht hB hz hr hr₀
    (D := f.spot C j 1) (H₀.radius_step hn h₁) (H₀.fix_y h₀ h₁).size (H₀.basic _ h₁)
  have hfee : f.slotCharge j*grain^(V.δ w (i j)) ≪ₐ grain^L := by
    rw [hi]
    exact (Z.fits.1.2.mul_left _).faint hc
  refine ⟨U',create hd hfee he hb ?_⟩
  have hres := Z.response_eq U (Record.flight f C j) (H₀.basic _ h₁) hB.smooth hB.exact ht
    ((tiny_limit.eventually hc').mono fun _ hu => hu.symm) (trial_zero he h₀')
  filter_upwards [hres,hu'] with p hp he'
  rw [hp,← he']
  rfl

end Hierarchy.Family

end STLC3
