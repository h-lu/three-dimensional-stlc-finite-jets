/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


structure Spot where
  q : ℝ → Space
  p : ℝ → Space

namespace Spot
variable (S : Spot)

def x := along tiny fun s => (S.q s).1
def y := along tiny fun s => (S.q s).2.1
def z := along tiny fun s => (S.q s).2.2
def px := along tiny fun s => (S.p s).1
def py := along tiny fun s => (S.p s).2.1
def pz := along tiny fun s => (S.p s).2.2

def dx := along tiny (radial (fun s => (S.q s).1))
def dy := along tiny (radial (fun s => (S.q s).2.1))
def dz := along tiny (radial (fun s => (S.q s).2.2))

def eval (f : Space → ℝ) := along tiny (f ∘ S.q)
def vx (Y : Space → Space) := S.eval fun q => (Y q).1
def vy (Y : Space → Space) := S.eval fun q => (Y q).2.1
def vz (Y : Space → Space) := S.eval fun q => (Y q).2.2
def pay (Y : Space → Space) := S.vx Y * S.px + S.vy Y * S.py + S.vz Y * S.pz
def spin (Y : Space → Space) := S.dx * S.vy Y - S.dy * S.vx Y
def budget := S.dx*S.px + S.dy*S.py + S.dz*S.pz

structure Basic : Prop where
  state : AnalyticAt ℝ S.q 0
  origin : S.q 0 = 0
  dual : AnalyticAt ℝ S.p 0
  vertical : (S.p 0).2.2 = 1
  xp : 0 < S.x
  yp : 0 < S.y
  narrow : S.y ≪ₐ S.x
  height : S.z ≲ₐ S.x

variable {S}
namespace Basic
variable (h : S.Basic)
include h

lemma tends : Tendsto S.q (tiny : Filter ℝ) (𝓝 0) := by
  rw [← h.origin]
  exact h.state.continuousAt.tendsto.comp tiny_limit

lemma x_an : AnalyticAt ℝ (fun s => (S.q s).1) 0 := (analytic_fst _).comp h.state
lemma y_an : AnalyticAt ℝ (fun s => (S.q s).2.1) 0 := (analytic_fst _).comp ((analytic_snd _).comp h.state)
lemma z_an : AnalyticAt ℝ (fun s => (S.q s).2.2) 0 := (analytic_snd _).comp ((analytic_snd _).comp h.state)
lemma small : S.x ≪ₐ 1 := infinitesimal.mpr (continuous_fst.tendsto _ |>.comp h.tends)
lemma thin : S.y ≪ₐ 1 := h.narrow.trans h.small.weak
lemma xs : Solid S.x := real_solid h.x_an h.xp.ne'
lemma ys : Solid S.y := real_solid h.y_an h.yp.ne'
lemma xrate : S.dx ≍ₐ S.x :=
  ⟨real_radial h.x_an,real_euler h.x_an (by rw [h.origin]; rfl)⟩
lemma yrate : S.dy ≍ₐ S.y :=
  ⟨real_radial h.y_an,real_euler h.y_an (by rw [h.origin]; rfl)⟩
lemma zrate : S.dz ≍ₐ S.z :=
  ⟨real_radial h.z_an,real_euler h.z_an (by rw [h.origin]; rfl)⟩

end Basic
end Spot
end FastSector

end STLC3
