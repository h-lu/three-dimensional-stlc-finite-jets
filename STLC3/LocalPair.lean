/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CenteredBracket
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

open PlaneWeight Visit Sheet 
variable {w : PlaneWeight} {L : ℕ} {M : Value tiny} {y : Fin n}


structure LocalPair (f : Family B D F i X univ K) (C : Lens V) (j j' : Fin n)
    (w : PlaneWeight) (L : ℕ) extends ScaledPair f tiny id j j' Space where
  focus : Focus C w 0 L
  chart : φ = focus.φ
  source : ∀ᶠ s in tiny, focus.site (s,0) = (f.spot C j 1).q s
  tracks : ∀ y ∈ Icc j j', focus.Tracks (i y) (d y) (U y)

namespace LocalPair
variable (A : LocalPair f C j j' w L)


lemma origin (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (s : ℝ) :
    (f.spot C j 1).q s = C.read ((after f j).q s) := Record.loc_after f C j s

lemma derivative : ∀ᶠ s in tiny, ∀ v : Space,
    A.spatialD s v = fderiv ℝ C.write ((f.spot C j 1).q s) (w.D 0 L s v) := by
  filter_upwards [A.source,(Record.planar C f j 1).eventually C.write_an.eventually_analyticAt]
    with s he ha v
  have hd := A.focus.spatial s 0 (by rw [he]; exact ha)
  rw [ScaledPair.spatialD,show A.toScaledPair.φ = _ from A.chart,hd.fderiv,
    ContinuousLinearMap.comp_apply,he]

lemma paired : ∀ᶠ s in tiny, ∀ v : Space,
    (after f j).p s (A.spatialD s v) = dot3 ((f.spot C j 1).p s) (w.D 0 L s v) := by
  filter_upwards [A.derivative,(Record.planar C f j 1).eventually C.write_eq]
    with s he hc v
  rw [he,hc,← f.last_dual j s]
  have hh := pay3 F ((f.record C j).p (s,1)) (w.D 0 L s v)
  conv_lhs at hh => simp only [record,Sheet.convertSheet,one_smul,ContinuousLinearMap.comp_apply]
  rw [Record.point]
  exact hh

lemma dual (hb : (f.spot C j 1).Basic) (hw : (f.spot C j 1).Fits w)
    (hc : Cutoff M L) (hm : (f.spot C j 1).mass ≲ₐ M) :
    ∃ p, Tendsto (A.toScaledPair.dual (fun s => s^L)) (tiny : Filter ℝ) (𝓝 p) := by
  obtain ⟨p,hp,he⟩ := hb.normal hw hc hm
  refine ⟨rowForm (p 0),((rowForm_cont.tendsto _).comp
    (hp.continuousAt.tendsto.comp tiny_limit)).congr' ?_⟩
  filter_upwards [A.paired,he,tiny_pos] with s ha hh hs
  apply ContinuousLinearMap.ext
  intro v
  change rowForm (p s) v = (s^L)⁻¹ * (after f j).p s (A.spatialD s v)
  rw [ha,hh,rowForm_apply,inv_mul_cancel_left₀ (pow_ne_zero _ hs.ne')]

end LocalPair
end Hierarchy.Family

end STLC3
