/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxProjection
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


def scan (f : Family B D F i X univ K) (j : Fin n) (z : ℝ × ℝ) :=
  z.1 * f.sweep j (fun _ => F.P) z

lemma scan_analytic (f : Family B D F i X univ K) (j : Fin n) :
    AnalyticAt ℝ (f.scan j) 0 :=
  (analytic_fst _).fun_mul (f.sweep_analytic j (J := fun _ => F.P) analyticAt_const)

lemma Pick.scale_cross (a : f.Pick j) :
    Scale.along tiny (a.visit.cross (X.vertex (i j))) =
      Scale.along tiny (radial a.visit.base) * Scale.along tiny (f.sweep j (fun _ => F.P) ∘ a.path) := by
  rw [← along_mul,Scale.along_eq]
  filter_upwards [a.cross_eq.filter_mono tiny_le,
    tiny_limit.eventually (radial_map (ContinuousLinearMap.fst ℝ ℝ ℝ) a.analytic)] with s hs he
  change radial a.visit.base s = (radial a.path s).1 at he
  rw [hs,he]
  rfl

lemma Pick.scale_scan (a : f.Pick j) :
    Scale.along tiny (f.scan j ∘ a.path) =
      Scale.along tiny a.visit.base * Scale.along tiny (f.sweep j (fun _ => F.P) ∘ a.path) :=
  along_mul _ _ _

namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma fast_pick (hj : f.Live j) (hd : i j = d.val) (a : f.Pick j) :
    Scale.along tiny (G.D.Y.A ∘ a.visit.q) ≲ₐ Scale.along tiny (f.scan j ∘ a.path) ∧
    Scale.along tiny (f.scan j ∘ a.path) ≲ₐ Scale.along tiny (G.D.Y.A ∘ a.visit.q) := by
  have hn := a.visit.slot_negative A.actual a.slot hj
  have hu := A.project_upper hn G.analytic G.vertical
  have hl := A.project_lower hn G.analytic G.vertical G.area
  rw [a.scale_cross,hd,G.projected a.visit.q_analytic a.visit.q_zero,Dominated.neg_left] at hu
  rw [a.scale_cross,hd,G.projected a.visit.q_analytic a.visit.q_zero,Dominated.neg_right] at hl
  have hy := G.D.Y.axis.comp_of_eq a.visit.q_analytic a.visit.q_zero
  have hz : (G.D.Y.A ∘ a.visit.q) 0 = 0 := by rw [Function.comp_apply,a.visit.q_zero,G.D.Y.base.2.1]
  rw [a.scale_scan]
  exact ⟨((real_euler hy hz).trans hu).trans ((real_radial a.visit.analytic).mul_right _),
    (((real_euler a.visit.analytic a.visit.zero).mul_right _).trans hl).trans (real_radial hy)⟩

end Scene
end Hierarchy.Family
end STLC3
