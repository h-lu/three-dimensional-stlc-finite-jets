/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

open ArcFlow
variable {a : ℝ → ℝ} {v : Input m} {V : Field} {e : ℕ} {u : State}

open Turn
variable {j : Label m} {C : ℝ}

variable {t : ℝ → ℝ} {H : Stage F X X.opposite α M N n n}

variable {w}
theorem Negative.fast (hn : w.Negative (X.vertex j)) (A : RadialArc w.plane)
    (h : f.Realizes H.left H.right b c) (hb : 0 < b) (hα : α ≤ 2*b)
    (hz : F.Z (X.vertex j 0) = 0) (hm : F.P (X.vertex j 0) ≠ 0) :
    w.Transverse (X.vertex j) (5*b) := by
  obtain ⟨t,k,u,hu,hp,ho,he⟩ := hn.fast_data A h hb hα hm
  have hv := w.normal_one h (X.vertex j 0)
  rw [hz,zero_sub,abs_neg] at hv
  have h₀ := cost_bound hp hm ho (show 0 < (b:ℝ) from hb) he hv
  have h₁ : AnalyticAt ℝ (fun s => X.vertex j (w.raised s)) 0 :=
    (X.velocity_analytic (corner j)).comp_of_eq w.raised_analytic w.raised_zero
  have hl := cost_leading (F := F) (b := 5*b) hu h₁ w.normal_analytic (by
    rw [w.raised_zero]; exact h₀)
  filter_upwards [hl,w.projected,w.normal_tangent h] with s hs ht hr
  rw [liftCross,ht.2]
  exact cost_project (s := radial t s) hr rfl hs

/-- For every vertex the same estimate holds on any selection, including
selections in the interior of a segment. The stage has one or more
reserved slots and may include additional profiles. -/
theorem Negative.transverse (hn : w.Negative (X.vertex j)) (A : RadialArc w.plane)
    (h : f.Realizes H.left H.right b c) (hb : 0 < b) (hα : α ≤ b)
    (hz : F.Z (X.vertex j 0) = 0) (hr : Pieces X F.Z μ R)
    (hg : H.Reserved ((options X F.Z μ R).many (k+1))) :
    w.Transverse (X.vertex j) (5*b) := by
  have ha : α ≤ 2*b := by linarith [show 0 < (b:ℝ) from hb]
  by_cases hm : F.P (X.vertex j 0) = 0
  · have hh := F.point_coord (X.vertex j 0)
    rw [hm,hz] at hh
    have hv : X.velocity (corner j) 0 = 0 := hh.symm.trans (map_zero F.symm)
    exact (Negative.slow (v := corner j) hn A h hb ha
      (w.uniform_barrier h hα hr.options_mem hg) (allows_vertex _ _ _ _ _ _) hv).mono
      (by linarith [show 0 < (b:ℝ) from hb])
  exact hn.fast A h hb ha hz hm

theorem Negative.crossing (hn : w.Negative (X.vertex j))
    (h : f.Realizes H.left H.right b c) (hc : 0 < c) (hb : 0 < b) (hB : 0 < B)
    (hα : α ≤ b) (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hr : Pieces X F.Z μ R) (hg : H.Reserved ((options X F.Z μ R).many (k+1))) :
    w.Crossing (X.vertex j) (80*b) := by
  obtain ⟨A⟩ := w.arc h hc hb hB
  rw [show 80*(b:ℝ) = 16*(5*b) by ring]
  exact hn.actual A h (X.velocity_analytic (corner j)) (by positivity)
    (hn.transverse A h hb hα (ho.fields hX j) hr hg)

lemma Crossing.nonzero (hc : w.Crossing V C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.cross V s ≠ 0 ∧ w.liftCross V s ≠ 0 := by
  filter_upwards [hc] with s hs
  exact ⟨right_ne_zero_of_mul hs.1.ne',left_ne_zero_of_mul hs.1.ne'⟩

end Visit
end Hierarchy.Family
end STLC3
