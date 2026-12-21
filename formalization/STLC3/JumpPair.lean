/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowJump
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
variable {A : f.Scene b α μ R k} {j' y : Fin n}

namespace Blowup
variable {Z : h.Blowup A C w l r t L p}

namespace Jump
variable (J : Z.Jump j j')

def focus := Record.focus (Z.normalized J.first)

def fields (y : Fin n) : ℝ × Space → Space := by
  classical
  exact if hy : h.InWindow l r y then J.focus.field (Z.chosen hy) else 0

lemma field_eq (hy : h.InWindow l r y) :
    J.fields y = J.focus.field (Z.chosen hy) := by simp [fields,hy]

def pair : ScaledPair f tiny id j j' Space where
  lt := J.forward
  base := tendsto_id.mono_left tiny_le
  φ := J.focus.φ
  start := Record.start (Z.normalized J.first)
  d y s := s^(V.δ w (i y))
  U := J.fields
  field := by
    intro y hy
    rw [J.field_eq (J.between hy)]
    exact J.focus.scale _
  pos := fun _ _ => tiny_pos.mono fun _ hs => pow_pos hs _
  short := by
    intro y hy
    have ht := Z.window.time_limit A Z.common Z.ready (J.between (Ioo_subset_Icc_self hy))
    change Tendsto _ _ (𝓝 (Z.piece y).τ) at ht
    rwa [J.gap y hy] at ht

lemma velocity (hy : y ∈ Icc j j') :
    J.pair.velocity y = (Z.chosen (J.between hy)).limit ((Z.piece j).q 1) := by
  have hv := J.pair.velocity_limit hy
  change Tendsto (fun s => J.fields y (s,0)) _ _ at hv
  rw [J.field_eq (J.between hy)] at hv
  have ht : Tendsto (fun s => (s,(0:Space))) (tiny : Filter ℝ) (𝓝 0) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  have he := tendsto_nhds_unique hv ((J.focus.field_an _).continuousAt.tendsto.comp ht)
  exact he.trans (J.focus.field_zero _)

lemma slope (hy : y ∈ Icc j j') (u : Space) :
    J.pair.slope y u = fderiv ℝ (Z.chosen (J.between hy)).limit ((Z.piece j).q 1)
      (PlaneWeight.H t 0 u) := by
  let D₀ := Z.chosen (J.between hy)
  have ht : Tendsto (fun s => (s,(0:Space))) (tiny : Filter ℝ) (𝓝 0) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  have hF := J.focus.field_an D₀
  have h₁ := Sheet.tendsto_apply (J.pair.slope_limit hy) (tendsto_const_nhds (x := u))
  have h₂ := Sheet.tendsto_apply (hF.fderiv.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds (x := ((0:ℝ),u)))
  refine Eq.trans (tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_) (J.focus.slope D₀ u)
  filter_upwards [ht.eventually hF.eventually_analyticAt] with s hs
  change fderiv ℝ (fun x => J.fields y (s,x)) 0 u = _
  rw [J.field_eq (J.between hy)]
  exact DFunLike.congr_fun (hs.differentiableAt.hasFDerivAt.comp
    (f := fun x => (s,x)) _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv u

end Jump
end Blowup
end Node
end Hierarchy.Family

end STLC3
