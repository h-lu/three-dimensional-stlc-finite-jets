/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideGradient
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

namespace Active
variable (h : S.Active C i M T)
include h


lemma passive_price (hs : S.Passive V i) (hl : S.Low M) :
    T ≲ₐ S.y ∧ S.z ≲ₐ S.y := h.slow_entry hs.1 hl (same _) hs.2.weak

lemma passive_plane (hs : S.Passive V i) (hl : S.Low M) (hm : S.mass ≲ₐ R) :
    S.vx (C.vector i) * S.px ≲ₐ R ∧ S.vy (C.vector i) * S.py ≲ₐ R ∧
    S.x * S.eval (grad (C.f i) eX) * S.py ≲ₐ R := by
  have ht := (h.passive_price hs hl).2
  have hu := h.toBasic.vx_slow C hs.1
  obtain ⟨hf,hg⟩ := h.toBasic.side_bound C h.ready i hs.2.weak (same _) ht
  exact ⟨(hu.mul_right _).trans (S.xp_size.trans hm),
    (hf.mul_right _).trans (S.yp_size.trans hm),(hg.mul_right _).trans (S.yp_size.trans hm)⟩

lemma passive_height (hs : S.Passive V i) (hl : S.Low M) (hm : S.mass ≲ₐ R) (ht : T ≲ₐ R) :
    S.vz (C.vector i) ≲ₐ R := by
  obtain ⟨hx,hy,_⟩ := h.passive_plane hs hl hm
  have he := h.charge
  rw [pay] at he
  have hh := (Dominated.neg_left.mpr ht).sub (hx.add hy)
  rw [← he,add_sub_cancel_left] at hh
  have hp := h.toBasic.unit.lower.mul_left (S.vz (C.vector i))
  rw [mul_one] at hp
  exact hp.trans hh

lemma passive_trace (hs : S.Passive V i) (hl : S.Low M) (hm : S.mass ≲ₐ R)
    (ht : T ≲ₐ R) (hb : S.budget ≲ₐ R) :
    S.atPlane (C.G i) ≲ₐ R := by
  have he := (h.toBasic.trace_error (C.g_an i)).trans (h.toBasic.altitude hm hb)
  have hh := (h.passive_height hs hl hm ht).sub he
  change S.vz (C.vector i) - (S.vz (C.vector i) - S.atPlane (C.G i)) ≲ₐ R at hh
  rwa [sub_sub_cancel] at hh

lemma passive_gradient (hs : S.Passive V i) (hl : S.Low M) (hm : S.mass ≲ₐ R)
    (ht : T ≲ₐ R) (hb : S.budget ≲ₐ R) (hg : S.Regular (C.G i)) :
    S.x*S.eval (grad (C.g i) eX) ≲ₐ R ∧ S.y*S.eval (grad (C.g i) eY) ≲ₐ R :=
  (h.toBasic.gradient (C.g_an i) ((hg.control h.toBasic).trans
    (h.passive_trace hs hl hm ht hb)) (h.toBasic.altitude hm hb)).2

end Active
end Spot
end FastSector

end STLC3
