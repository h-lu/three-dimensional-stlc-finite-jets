/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LimitConstraints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {β : Value tiny} {d : κ → Value tiny}

namespace Comparable
variable (h : G.Comparable e o R S β) (p : G.TimeFactors o R S d)
include h p

lemma sweep_bound (i : Fin n) (hu : Inside u) (hb : G.Y (G.l i) 0 ≠ 0) :
    R*S ≲ₐ d (G.l i) * G.sweep i u := by
  have ha := h.area i _ hu hb
  rcases p.sharp (G.l i) with hh|hh
  · rw [hh,fast_base hb]
    exact ((h.ysize i _ hu).2.trans ((left_abs _ _).trans ha)).mul_left _
  have ht := (h.xsize i _ hu).2.mul (AxisChoice.size_bound (o (G.l i)) (h.xsize i _ hu).2)
  have hw := (ht.trans ((right_abs _ _).trans ha)).mul_left (d (G.l i))
  rw [mul_left_comm,hh] at hw
  exact hw

end Comparable
end Transport.FlowWord

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable (C : Lens V)

lemma orientation : ∀ᶠ q in 𝓝 (0:State), ∀ v u,
    Transport.area F (fderiv ℝ C.χ q v) (fderiv ℝ C.χ q u) =
      C.ε * C.η * Transport.area F (fderiv ℝ V.box.χ q v) (fderiv ℝ V.box.χ q u) := by
  filter_upwards [C.change_basis] with q he v u
  simp only [he,Frame.det_eq,Box.first_axis,Box.second_axis]
  ring

end Lens
end FastSector

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}

def spin (A : Sheet) (F : Frame) (W : Field) (r s : ℝ) :=
  Transport.area F (delta A.q s (s,r)) (W (A.q (s,r)))

lemma spin_eq {s : ℝ} (ha : AnalyticAt ℝ A.q (s,r)) {Y : Space → Space}
    (W : Field) (he : W (A.q (s,r)) = Box.axes F (Y (A.loc F (s,r)))) :
    A.spin F W r s = rate (A.X F) r s * (Y (A.loc F (s,r))).2.1 -
      rate (A.Y F) r s * (Y (A.loc F (s,r))).1 := by
  rw [spin,he,delta,loc_delta ha F,Frame.det_eq,Box.first_axis,Box.second_axis,
    Box.first_axis,Box.second_axis]
  have hx := tangent_radial (x_an ha F)
  have hy := tangent_radial (y_an ha F)
  unfold delta at hx hy
  rw [hx,hy]
  rfl

end Transport.Sheet

end STLC3
