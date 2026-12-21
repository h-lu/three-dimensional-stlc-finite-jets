/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialReading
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
variable {w : PlaneWeight} {f g : ℝ × ℝ → ℝ} {a b : ℕ × ℕ} {c : ℝ}


def atPlane (S : Spot) (f : ℝ × ℝ → ℝ) :=
  S.eval fun q => f (q.1,q.2.1)

def Fits (S : Spot) (w : PlaneWeight) := S.x ≍ₐ w.R ∧ S.y ≍ₐ w.S

lemma Basic.fits (h : S.Basic) : ∃ w, S.Fits w := by
  obtain ⟨u,hu,hou,hul⟩ := real_order h.x_an h.xp.ne' h.small
  obtain ⟨v,_,hov,hvl⟩ := real_order h.y_an h.yp.ne' h.thin
  have he := grain_index (hvl.trans (h.narrow.weak.trans hou))
  exact ⟨⟨u,v,hu,he⟩,⟨hou,hul⟩,hov,hvl⟩

lemma Fits.read (h : S.Fits w) (hb : S.Basic) (he : Principal w f a c) :
    S.atPlane f - scalar tiny c * val a S.x S.y ≪ₐ val a S.x S.y :=
  he.eval hb.x_an hb.y_an hb.xp hb.yp h.1 h.2

def Shows (S : Spot) (f : ℝ × ℝ → ℝ) (a : ℕ × ℕ) (c : ℝ) :=
  ∃ w, S.Fits w ∧ Principal w f a c

lemma Basic.shows (h : S.Basic) (hf : AnalyticAt ℝ f 0)
    (he : Monom.First (support f) a S.x S.y) : S.Shows f a (Taylor.cell f a.1 a.2) := by
  obtain ⟨w,hw⟩ := h.fits
  exact ⟨w,hw,(he.congr hw.1 hw.2).principal hf⟩

namespace Shows
variable (h : S.Shows f a c)
include h

lemma radial : S.Shows (Monom.dx f) a (a.1*c) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,he.radial⟩

lemma transverse : S.Shows (Monom.dy f) a (a.2*c) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,he.transverse⟩

lemma read (hb : S.Basic) :
    S.atPlane f - scalar tiny c * val a S.x S.y ≪ₐ val a S.x S.y := by
  obtain ⟨w,hw,he⟩ := h
  exact hw.read hb he

lemma bound (hb : S.Basic) : S.atPlane f ≲ₐ val a S.x S.y :=
  add_diff (h.read hb).weak ((scalar_size _ _).bounded _)

lemma leading (hb : S.Basic) (hc : c ≠ 0) : S.atPlane f ∼ₐ scalar tiny c * val a S.x S.y :=
  (h.read hb).trans (scalar_factor hc _).2

lemma size (hb : S.Basic) (hc : c ≠ 0) : S.atPlane f ≍ₐ val a S.x S.y :=
  (h.leading hb hc).size.trans (scalar_factor hc _)

end Shows
end Spot
end FastSector

end STLC3
