/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ConstantLateral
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

def Pattern.radialPart (P : Pattern C) (i : Label m) (S : Spot) :=
  S.P C - scalar tiny (P.share i)*P.G S

namespace Spot

lemma fee_remains_small (hs : S.Basic)
    (hx : S.x ∼ₐ D.x) (hy : S.y ≤ D.y) (hb : 0 < P.b)
    (hm : T*C.l₀ i S ≪ₐ P.G S) : T*C.l₀ i D ≪ₐ P.G D := by
  let t := D.y/S.y
  have ht : 1 ≤ t := (one_le_div hs.yp).mpr hy
  have hf : D.y = t*S.y := (div_mul_cancel₀ _ hs.yp.ne').symm
  have hw : t*P.G S ≤ t^P.b*P.G S :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ ht hb.ne') (P.nn hs)
  have hu := below (mul_nonneg (zero_le_one.trans ht) (P.nn hs)) hw
  exact ((fee_scaled hx.symm hf C i T).upper.faint (hm.mul_left t)).trans
    (hu.trans (profile_scaled hx.symm hf P).lower)

lemma radial_step (hu : Under (T*C.l₀ i S) (T*C.l₀ i D))
    (ht : T*C.l₀ i D ≲ₐ R) (he : P.offset i T S - P.offset i T D ≪ₐ R)
    (hb : P.B j = P.B i) : Slack (P.radialPart j S) (P.radialPart j D) R := by
  have hh : scalar tiny (V.height i) ≥ 0 :=
    scalar_le.mpr (Nat.cast_nonneg (α := ℝ) _)
  obtain ⟨w,hw,hle⟩ := (hu.2.scale ht).multiply hh (scalar_size _ _)
  obtain ⟨u,hu',hu''⟩ := Slack.of_error he
  refine ⟨w+u,hw.add hu',?_⟩
  rw [Pattern.radialPart,Pattern.radialPart,show P.share j = P.share i by
    rw [Pattern.share,Pattern.share,hb]]
  unfold Pattern.offset Pattern.primitive at hu''
  linarith only [hle,hu'']

lemma Close.radial_step (h : S.Close D 0) (hd : D.mass ≲ₐ R) (hg : P.G D ≲ₐ R)
    (i : Label m) : Slack (P.radialPart i S) (P.radialPart i D) R := by
  apply Slack.of_error
  rw [Pattern.radialPart,Pattern.radialPart,sub_sub_sub_comm,← mul_sub]
  exact (h.signed C (no_size _) hd).1.sub (Faint.unit_mul (scalar_size _ _)
    ((h.profile P).error.trans hg))

lemma radial_ends (hp : S.P C ≪ₐ R) (hq : D.P C ≪ₐ R)
    (ha : (P.a:ℝ)*P.B i < 0) (hb : 0 < P.b)
    (he : Slack (P.radialPart i S) (P.radialPart i D) R) : Slack (P.G D) (P.G S) R := by
  have hh : 0 < P.share i := div_pos (neg_pos.mpr ha) (Nat.cast_pos.mpr hb)
  apply Slack.cancel (a := scalar tiny (P.share i)) _ (scalar_pos.mpr hh) (scalar_lower hh.ne')
  obtain ⟨u,hu,h⟩ := he
  exact ⟨u + (D.P C - S.P C),hu.add (hq.sub hp),by unfold Pattern.radialPart at h; linarith⟩

end Spot
end FastSector

end STLC3
