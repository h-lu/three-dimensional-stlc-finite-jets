/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitUnits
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

open MonotoneChart FastSector
variable {U₀ : Direction F X} {d : FastLabel F X} (G : FastSector.Box U₀ d)

variable {u : ℝ → ℝ}

open Visit

namespace Visit
variable (w : f.Visit)

lemma read_time (hj : w.AtSlot j) (hl : f.Live j) (hd : i j = d.val) :
    Scale.along tiny (w.read G (1,0,0)) =
    -Scale.along tiny (fun s => f.toll (w.base s) j) := by
  rw [← along_neg,Scale.along_eq]
  refine Eventually.filter_mono tiny_le ?_
  filter_upwards [w.slot_price hj hl,w.q_limit.eventually G.D.inv.pulls,
    w.q_limit.eventually G.straight,w.q_limit.eventually (G.D.axis.stationary G.D.Y.axis),
    w.q_limit.eventually (G.D.level.stationary G.D.Y.height)] with s hh hp he ha hz
  unfold MonotoneChart.rate at he ha hz
  rw [hd,hp _ _,he,ha,hz] at hh
  exact hh

lemma read_balance (h : f.Realizes P Q b c) :
    Scale.along tiny (radial (G.D.Y.T ∘ w.q))*Scale.along tiny (w.read G (1,0,0)) +
    Scale.along tiny (radial (G.D.Y.A ∘ w.q))*Scale.along tiny (w.read G (0,1,0)) +
    Scale.along tiny (radial (G.D.Y.Z ∘ w.q))*Scale.along tiny (w.read G (0,0,1)) =
    -Scale.along tiny w.B₀ := by
  rw [← along_mul,← along_mul,← along_mul,← along_add,← along_add,← along_neg,Scale.along_eq]
  refine Eventually.filter_mono tiny_le ?_
  filter_upwards [w.pairing h, w.q_limit.eventually G.D.inv.pulls,
    (Twin.chain w.q_analytic w.q_zero G.D.Y.time).filter_mono nhdsWithin_le_nhds,
    (Twin.chain w.q_analytic w.q_zero G.D.Y.axis).filter_mono nhdsWithin_le_nhds,
    (Twin.chain w.q_analytic w.q_zero G.D.Y.height).filter_mono nhdsWithin_le_nhds]
    with s hh hp he ha hz
  rw [hp _ _,he,ha,hz,gradient_eval] at hh
  exact hh

lemma read_slope :
    Scale.along tiny (radial (G.D.Y.T ∘ w.q)) ≲ₐ mag tiny w.q := by
  have he := Twin.chain w.q_analytic w.q_zero G.D.Y.time
  rw [← Scale.along_eq.mpr (he.filter_mono (tiny_le.trans nhdsWithin_le_nhds))]
  exact mag_clm (mag_limit (G.D.Y.time.fderiv.continuousAt.tendsto.comp
    (w.q_limit.mono_left tiny_le))) (mag_radial w.q_analytic)


lemma read_height (h : f.Realizes P Q b c) (hj : w.AtSlot j)
    (hl : f.Live j) (hd : i j = d.val)
    {C : Value tiny}
    (ht : mag tiny w.q * Scale.along tiny (fun s => f.toll (w.base s) j) ≲ₐ C)
    (ha : Scale.along tiny (G.D.Y.A ∘ w.q) ≲ₐ C)
    (he : Scale.along tiny w.B₀ ≲ₐ C) :
    Scale.along tiny (G.D.Y.Z ∘ w.q) ≲ₐ C := by
  apply (real_euler (G.D.Y.height.comp_of_eq w.q_analytic w.q_zero)
    (by rw [Function.comp_apply,w.q_zero,G.D.Y.base.2.2])).trans
  have hu := (w.read_up G).mul_left (Scale.along tiny (radial (G.D.Y.Z ∘ w.q)))
  rw [mul_one] at hu
  apply hu.trans
  rw [eq_sub_of_add_eq' (w.read_balance G h)]
  refine (Dominated.neg_left.mpr he).sub (Dominated.add ?_ ?_)
  · rw [w.read_time G hj hl hd,mul_neg,Dominated.neg_left]
    exact ((w.read_slope G).mul_right _).trans ht
  · exact ((real_radial (G.D.Y.axis.comp_of_eq w.q_analytic w.q_zero)).trans ha).mul_bound
      (w.read_size G _)

end Visit
end Hierarchy.Family
end STLC3
