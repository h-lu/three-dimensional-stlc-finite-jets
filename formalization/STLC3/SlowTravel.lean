/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisDeterminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
open Tame.Preparation Scale
variable {g r : ℝ × ℝ → ℝ} {t : ℝ → ℝ}


lemma OnSlot.slow (ht : f.OnSlot j t) (hz : X.vertex (i j) 0 = 0) :
    mag tiny (fun s => f.sampleAt j t s - f.entry j s) ≪ₐ mag tiny (f.entry j) := by
  let hv := corner_cube (i j)
  obtain ⟨J,hJ,h₀,he⟩ := factor_state (X.evolve_analytic hv)
  have hI : J 0 = ContinuousLinearMap.id ℝ State := by
    rw [h₀]
    exact ((hasFDerivAt_id (𝕜 := ℝ) (0:State)).congr_of_eventuallyEq
      (X.evolve_zero_time.mono fun _ ha => ha hv)).fderiv
  let p := fun s => (t s,f.entry j s,(0:State))
  have ha : Tendsto t (tiny : Filter ℝ) (𝓝 0) := ht.limit.snd_nhds
  have hh := (f.entry_analytic j).continuousAt.tendsto
  rw [f.entry_zero] at hh
  have hp : Tendsto p (tiny : Filter ℝ) (𝓝 0) :=
    ha.prodMk_nhds ((hh.comp tiny_limit).prodMk_nhds tendsto_const_nhds)
  have hL : mag tiny (fun s => J (p s) - ContinuousLinearMap.id ℝ State) ≪ₐ 1 := by
    apply mag_small.mpr
    simpa only [hI,sub_self,Function.comp_def] using
      (hJ.continuousAt.tendsto.comp hp).sub
        (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ State))
  have hu := (below (mag_nn _ _) (mag_apply tiny _ (f.entry j))).faint (hL.bounded _)
  refine (mag_eq (g := fun s => (J (p s) - ContinuousLinearMap.id ℝ State) (f.entry j s))
    ?_).symm ▸ hu
  filter_upwards [hp.eventually he,ht.limit.eventually (f.strip_evolve j),
    ha.eventually (System.evolve_stationary hv hz)] with s hs hr hh
  change X.evolve hv (t s) (f.entry j s) - X.evolve hv (t s) 0 =
    J (p s) (f.entry j s - 0) at hs
  rw [hh,sub_zero,sub_zero] at hs
  rw [sampleAt,hr,hs]
  rfl

lemma OnSlot.travel (ht : f.OnSlot j t) {u : ℝ → ℝ} (hu : f.OnSlot j u)
    (hz : X.vertex (i j) 0 = 0) :
    mag tiny (f.sampleAt j t) ≲ₐ mag tiny (f.sampleAt j u) :=
  ((mag_triangle _ (f.entry j)).take (same _) (ht.slow hz).weak).trans
    (mag_close (mag_rev (hu.slow hz)))

end Hierarchy.Family
end STLC3
