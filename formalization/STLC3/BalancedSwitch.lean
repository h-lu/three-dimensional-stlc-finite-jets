/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectError
public import STLC3.SwitchWeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

namespace ScaledPair
variable (A : ScaledPair f u s j k E)

open Turn
variable {M σ L H : α → ℝ} {Z : Field} {V W : α → E → E}
    {π : E →L[ℝ] Plane} {J : α → E} {p : E →L[ℝ] ℝ}

/-- The first variation of the prefix and the vertical line, both
expressed in the same frozen chart as the fields. -/
structure Coordinates (Z : Field) (π : E →L[ℝ] Plane) (J : α → E) : Prop where
  radial : ∀ᶠ a in u, A.spatialD a (J a) = STLC3.radial (Visit.after f j).q (s a)
  vertical : ∀ᶠ a in u, ∀ v, π v = 0 → ∃ r : ℝ, A.spatialD a v =
    r • Z ((Visit.after f j).q (s a))

def variation (σ L H : α → ℝ) : Switch α n where
  j := j
  k := k
  σ := σ
  l a := A.d j a * L a
  h a := A.d k a * H a
  lt := A.lt

variable {A}
lemma Lift.column (hv : A.Lift l V) :
    ∀ᶠ a in u, ∀ h : f.moving.Regular i X (f.center (s a)),
      fderiv ℝ (A.Ψ a) 0 (V a 0) = A.d l a • (f.extended (s a) h).D
        ((f.extended (s a) h).e l) := by
  filter_upwards [hv.rel,A.stop] with a ha he h
  rw [ha.atPoint,Pi.smul_apply,he,f.terminal_eq]

lemma Coordinates.column (hc : A.Coordinates Z π J) :
    ∀ᶠ a in u, ∀ h : f.moving.Regular i X (f.center (s a)),
      fderiv ℝ (A.Ψ a) 0 (J a) =
        (f.extended (s a) h).D ((f.extended (s a) h).part j) := by
  filter_upwards [A.chain,hc.radial,A.base.eventually (f.suffix_part j)]
    with a ha he hp h
  rw [ha,he,hp]

lemma Coordinates.line (hc : A.Coordinates Z π J)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0) :
    ∀ᶠ a in u, ∀ v, π v = 0 → ∃ r : ℝ,
      fderiv ℝ (A.Ψ a) 0 v = r • f.columnK (f.normalizeMoving Z) (s a) j := by
  filter_upwards [A.chain,hc.vertical,A.base.eventually (f.suffix_column j hz hn)]
    with a ha he hp v hv
  obtain ⟨r,hr⟩ := he v hv
  refine ⟨r * (Visit.after f j).p (s a) (Z ((Visit.after f j).q (s a))),?_⟩
  rw [ha,hr,map_smul,hp,smul_smul]

lemma Coordinates.aligned (hc : A.Coordinates Z π J)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (hv : A.Lift j V) (hw : A.Lift k W)
    (he : ∀ᶠ a in u, σ a • π (J a) + L a • π (V a 0) + H a • π (W a 0) = 0) :
    ∀ᶠ a in u, (A.variation σ L H).Aligns f s Z a := by
  filter_upwards [he,hv.column,hw.column,hc.column,hc.line hz hn] with a he hi hk hj hd g
  obtain ⟨r,hr⟩ := hd (σ a • J a + L a • V a 0 + H a • W a 0)
    (by rw [map_add,map_add,map_smul,map_smul,map_smul,he])
  use r
  simp only [map_add,map_smul,hj g,hi g,hk g,smul_smul] at hr
  simp only [variation,Data.variation,map_add,map_smul,mul_comm (A.d j a),mul_comm (A.d k a)]
  exact hr

lemma signed_minors (x y z : Plane) :
    det y z • x + det z x • y + det x y • z = 0 := by
  ext r
  fin_cases r <;> simp [det] <;> ring

lemma det_limit {x y : Plane} {g h : α → Plane}
    (hg : Tendsto g (u : Filter α) (𝓝 x)) (hh : Tendsto h (u : Filter α) (𝓝 y)) :
    Tendsto (fun a => det (g a) (h a)) (u : Filter α) (𝓝 (det x y)) :=
  (det_cont.tendsto _).comp (hg.prodMk_nhds hh)

end ScaledPair
end Hierarchy.Family
end STLC3
