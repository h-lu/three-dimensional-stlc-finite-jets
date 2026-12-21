/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlaneTurn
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

def liftCross (V : Field) (s : ℝ) := det (radial w.plane s) (F.P (V (w.raised s)))
def cross (V : Field) (s : ℝ) := det (radial w.plane s) (F.P (V (w.q s)))

def Transverse (V : Field) (C : ℝ) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), ‖radial w.plane s‖ * w.drop V s < C * |w.liftCross V s|

lemma radial_ne (A : RadialArc w.plane) : ∀ᶠ s in 𝓝[>] (0:ℝ), radial w.plane s ≠ 0 :=
  (A.leading.euler A.pos).nonzero_right
    (smul_ne_zero (by exact_mod_cast A.pos.ne' : (A.k:ℝ) ≠ 0) A.ne)

lemma raised_leading (A : RadialArc w.plane) (h : f.Realizes G.left G.right b c)
    (hb : 0 < b) (ha : α ≤ 2*b) : ∃ u, Leading A.k w.raised u := by
  have hl : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖w.raised s‖ ≤
      (F.invNorm * (1+2*b)) * ‖w.plane s‖ := by
    filter_upwards [w.small h hb ha] with s hs
    have hh := F.coord_bound (w.raised s) 0
    simp only [map_zero,sub_zero,w.raised_P] at hh
    rw [plane,mul_assoc,add_mul,one_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right hs.2.1 _) F.invNorm_nonneg)
  obtain ⟨u,hu,_⟩ := A.leading.dominated w.raised_analytic hl
  exact ⟨u,hu⟩

lemma slow_leading (A : RadialArc w.plane) (h : f.Realizes G.left G.right b c)
    (hb : 0 < b) (ha : α ≤ 2*b) (hv : AnalyticAt ℝ V 0) (hz : V 0 = 0) :
    ∃ u, Leading A.k (fun s => F.P (V (w.raised s))) u := by
  obtain ⟨u,hu⟩ := w.raised_leading A h hb ha
  have he : Leading A.k (fun s => w.raised s - (0:State)) u := by simpa
  have he' := he.difference (b := fun _ => 0) hv w.raised_analytic analyticAt_const w.raised_zero rfl
  simp only [hz,sub_zero] at he'
  exact ⟨_,he'.clm (A := fun _ => F.P) analyticAt_const⟩

variable {w}
/-- Transverse estimate for a slow inserted field, with the radial
derivative in the determinant. This normalization avoids a change of
the arc parameter. -/
theorem Negative.slow (hn : w.Negative (X.velocity v)) (A : RadialArc w.plane)
    (h : f.Realizes G.left G.right b c) (hb : 0 < b) (ha : α ≤ 2*b)
    (hg : Protected F α w.raised w.price R) {hv : InCube v}
    (hm : Allows R w.raised X hv) (hz : X.velocity v 0 = 0) :
    w.Transverse (X.velocity v) (α+2*b) := by
  obtain ⟨u,hu⟩ := w.slow_leading A h hb ha (X.velocity_analytic v) hz
  obtain ⟨a,ha',he⟩ := orthogonal (A.leading.euler A.pos)
    (smul_ne_zero (by exact_mod_cast A.pos.ne' : (A.k:ℝ) ≠ 0) A.ne) hu
  filter_upwards [hn.residual_lower h hb hg hm ha',w.projected,w.radial_ne A,
    he.filter_mono nhdsWithin_le_nhds] with s hs hp ht he'
  rw [liftCross,← he'.2,mul_left_comm]
  rw [ArcFlow.residual,map_sub,map_smul,← hp.2] at hs
  exact mul_lt_mul_of_pos_left hs (norm_pos_iff.mpr ht)

end Visit
end Hierarchy.Family
end STLC3
