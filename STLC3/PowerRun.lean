/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerWindowCut
public import STLC3.TurnSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Positions FastSector
variable {m n B k M : ℕ} {F : Frame} {X : System m} {H : Fan F X}
    {K : ℝ} {b : ℝ≥0} {α μ : ℝ} {C : Finset Power}


/-- Actual stopped family with M consecutive groups in one sector.
Parameters K, b and α have their original meanings in the optimizer. -/
structure Run (H : Fan F X) (C : Finset Power) (M B : ℕ)
    (K : ℝ) (b : ℝ≥0) (α μ : ℝ) (k : ℕ) where
  n : ℕ
  i : Fin n → Label m
  f : Family B (alphabet m).length F i X univ K
  R : System.Move
  scene : f.Scene b α μ R k
  common : f.Common
  a : ℕ
  I : List (Label m)
  node : f.Node a I
  view : View H
  l : ℕ
  stable : node.Stable view C l (l+M)

theorem run_of_turning (H : Fan F X) (C : Finset Power) (M : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ {n : ℕ} {i : Fin n → Label m} {K : ℝ} {b : ℝ≥0}
      {α μ : ℝ} {k : ℕ}, Turning B (alphabet m).length F i X K b α μ k →
        Nonempty (Run H C M B K b α μ k) := by
  filter_upwards [fast_letter X (alphabet m).length,eventually_ge_atTop
    ((Nat.card (Fan.Tag F X)*4+1)*(Node.scaleLength C M+1))] with B hf hb
  rintro n i K b α μ k ⟨R,f,⟨A⟩,hc⟩
  obtain ⟨a,I,h⟩ := f.node
  obtain ⟨V,l,hp,hr,he⟩ := h.sector A hc H (hf A hc h) hb
  have W : h.Window V l (l+Node.scaleLength C M) := ⟨hp,Nat.le_add_right ..,hr,he⟩
  obtain ⟨σ,hσ,ho⟩ := Node.ordered A hc V
  obtain ⟨p,hp⟩ := W.cut (M := M) (C := C) ho hσ le_rfl
  exact ⟨⟨n,i,f,R,A,hc,a,I,h,V,p,hp⟩⟩

/-- Consequence of failure of the centered ball bound. The sheared
coordinates and both finite families of flow boxes are fixed before the
powers, number of groups, penalty parameters and time charges. -/
theorem forced_runs (hX : X.drift 0 = 0) (hst : X.STLC) (hf : ¬X.PowerBall) :
    ∃ (F : Frame) (H : Fan F X) (J : Fan F.flip X.opposite),
      F.Oriented X ∧ AxisChoice.Ready F X ∧ AxisChoice.Ready F.flip X.opposite ∧
      ∀ (C E : Finset Power) (M : ℕ), ∀ᶠ B : ℕ in atTop,
        ∀ (K : ℝ) (b : ℝ≥0) (α μ : ℝ) (k : ℕ),
          1 ≤ K → 0 < b → 0 < α → α ≤ (b:ℝ)/2 → 2 ≤ k →
          Nonempty (Run H C M B K b α μ k) ∨ Nonempty (Run J E M B K b α μ k) := by
  obtain ⟨G,hG⟩ := hst.oriented hX hf
  obtain ⟨F,ho,hr,ht⟩ := AxisChoice.both hG
  obtain ⟨H⟩ := Fan.exists_of ho hX
  obtain ⟨J⟩ := Fan.exists_of ho.flip (by simp [System.opposite,hX])
  refine ⟨F,H,J,ho,hr,ht,fun C E M => ?_⟩
  filter_upwards [run_of_turning H C M, run_of_turning J E M,eventually_ge_atTop 2]
    with B hu hv hb K b α μ k hK hB hp ha hk
  have hn : 2 ≤ B*B := by nlinarith
  exact (turning ho hX hst hf hp ha hB hn rfl (List.ofFn_get _) hK μ hk).imp
    (fun h => hu h) (fun h => hv h)

end Hierarchy.Family
end STLC3
