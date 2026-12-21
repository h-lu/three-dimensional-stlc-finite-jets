/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripEstimates
public import STLC3.CoordinateUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius Preparation STLC3.Scale
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : ℝ × ℝ → E} {a b : ℝ × ℝ → ℝ}

namespace OnStrip

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma near (h : ∀ u ∈ Icc (0:ℝ) 1, f =ᶠ[𝓝 (0,u)] g) : StripEq f g := by
  have ht := tube (P := fun z => f =ᶠ[𝓝 z] g) isCompact_Icc
    (fun u hu => (h u hu).eventuallyEq_nhds)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with s hs u hu
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hs u hu)

lemma tuple [FiniteDimensional ℝ E] {c : ℝ → E} (h : one.Tuple c) :
    OnStrip (fun z => c z.1) := by
  obtain ⟨g,hg,he⟩ := one_tuple h
  exact ⟨_,hg.comp Func.fst,he.mono fun _ hs _ _ => Eventually.of_forall fun _ => hs⟩

lemma clm_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {D : ℝ × ℝ → F →L[ℝ] G} {K : ℝ × ℝ → E →L[ℝ] F}
    (h : OnStrip D) (k : OnStrip K) :
    OnStrip (fun z => (D z).comp (K z)) :=
  (h.linear (ContinuousLinearMap.compL ℝ E F G)).clm k

end OnStrip
end Tame

namespace Transport
open SecondOrder Sheet
variable {W : Field} {L : BasisMap} {A : Sheet} {d t w c : ℝ} {x : State} {z : Domain}

lemma units_D (hw : AnalyticAt ℝ W x) (L : BasisMap) (t : ℝ) :
    fderiv ℝ (units L t W) (L x) =
      t • L.toContinuousLinearMap.comp ((fderiv ℝ W x).comp L.symm.toContinuousLinearMap) := by
  have hd := (show HasFDerivAt W (fderiv ℝ W x) (L.symm.toContinuousLinearMap (L x)) by
    simpa using hw.differentiableAt.hasFDerivAt).comp (L x)
      L.symm.toContinuousLinearMap.hasFDerivAt
  exact ((L.toContinuousLinearMap.hasFDerivAt.comp _ hd).const_smul t).fderiv

lemma Sheet.linear_delta (hp : AnalyticAt ℝ A.p z) (L : BasisMap) (d c w : ℝ) :
    delta (A.linear L d c).p w z =
      c • (delta A.p w z).comp L.symm.toContinuousLinearMap := by
  let R := (ContinuousLinearMap.compL ℝ State State ℝ).flip L.symm.toContinuousLinearMap
  have hd := (R.hasFDerivAt.comp z hp.differentiableAt.hasFDerivAt).const_smul c
  exact congrArg (fun D : Domain →L[ℝ] Axis => D (w,0)) hd.fderiv

end Transport
end STLC3
