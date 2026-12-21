/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BridgeCoefficient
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

structure Zoom (S : Spot) (w : PlaneWeight) (L : ℕ) where
  q : ℝ → Space
  analytic : AnalyticAt ℝ q 0
  fits : S.Fits w
  weight : w.y ≤ L
  state : ∀ᶠ s in tiny, w.D 0 L s (q s) = S.q s

lemma Basic.zoom (h : S.Basic) (hw : S.Fits w) (hl : grain^L ≲ₐ S.y)
    (hz : S.z ≲ₐ grain^L) : Nonempty (S.Zoom w L) := by
  obtain ⟨a,ha,hx⟩ := coefficient (L := w.x) h.x_an hw.1.1
  obtain ⟨b,hb,hy⟩ := coefficient (L := w.y) h.y_an hw.2.1
  obtain ⟨c,hc,hz⟩ := coefficient h.z_an hz
  refine ⟨⟨_,ha.prod (hb.prod hc),hw,grain_index (hl.trans hw.2.1),?_⟩⟩
  filter_upwards [tiny_limit.eventually hx,tiny_limit.eventually hy,tiny_limit.eventually hz]
    with s h₁ h₂ h₃
  exact Prod.ext h₁.symm (Prod.ext h₂.symm h₃.symm)

namespace Zoom
variable (Z : S.Zoom w L)
include Z

lemma scaled_x : AtScale S.x w.R (Z.q 0).1 :=
  AtScale.from_limit (((analytic_fst _).comp Z.analytic).continuousAt.tendsto.comp tiny_limit)
    (along_eq.mpr (Z.state.mono fun _ h => congrArg Prod.fst h.symm))

lemma scaled_y : AtScale S.y w.S (Z.q 0).2.1 :=
  AtScale.from_limit (((analytic_fst _).comp ((analytic_snd _).comp Z.analytic)).continuousAt.tendsto.comp
    tiny_limit) (along_eq.mpr (Z.state.mono fun _ h => congrArg (fun y : Space => y.2.1) h.symm))

lemma scaled_z : AtScale S.z (grain^L) (Z.q 0).2.2 :=
  AtScale.from_limit (((analytic_snd _).comp ((analytic_snd _).comp Z.analytic)).continuousAt.tendsto.comp
    tiny_limit) (along_eq.mpr (Z.state.mono fun _ h => congrArg (fun y : Space => y.2.2) h.symm))

lemma xp (h : S.Basic) : 0 < (Z.q 0).1 := Z.scaled_x.pos w.rpos Z.fits.1.2 h.xp
lemma yp (h : S.Basic) : 0 < (Z.q 0).2.1 := Z.scaled_y.pos w.spos Z.fits.2.2 h.yp

lemma same_x {w' : PlaneWeight} (Z' : D.Zoom w' L) (he : D.x ∼ₐ S.x) :
    w'.x = w.x ∧ (Z'.q 0).1 = (Z.q 0).1 := by
  have ht := Z'.fits.1.symm.trans (he.size.trans Z.fits.1)
  have hx := grain_equal ht.1 ht.2
  have hh := Z'.scaled_x
  rw [PlaneWeight.R,hx] at hh
  exact ⟨hx,hh.unique (Z.scaled_x.changed (he.error.trans Z.fits.1.1)) w.rpos.ne'⟩

lemma same_y {w' : PlaneWeight} (Z' : D.Zoom w' L) (he : D.y ∼ₐ S.y) :
    w'.y = w.y ∧ (Z'.q 0).2.1 = (Z.q 0).2.1 := by
  have ht := Z'.fits.2.symm.trans (he.size.trans Z.fits.2)
  have hy := grain_equal ht.1 ht.2
  have hh := Z'.scaled_y
  rw [PlaneWeight.S,hy] at hh
  exact ⟨hy,hh.unique (Z.scaled_y.changed (he.error.trans Z.fits.2.1)) w.spos.ne'⟩

end Zoom
end Spot
end FastSector

end STLC3
