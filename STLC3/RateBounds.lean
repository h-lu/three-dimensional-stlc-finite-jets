/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

lemma Track.identity (D : Track) (t v : ℝ) (hn : D.clock (t,v) ≠ 0) :
    D.clock (t,v) * (deriv D.H t - D.rate (t,v)) =
      deriv D.H t * D.f t (D.point (t,v)) - D.g t (D.point (t,v)) - D.fee := by
  have he : D.rate (t,v) = (D.g t (D.point (t,v)) + D.fee)/D.clock (t,v) := rfl
  rw [he,mul_sub,mul_div_cancel₀ _ hn]
  change D.f t (D.point (t,v)) * _ - _ = _
  ring

lemma Track.identity_ref (D : Track) (t : ℝ) (hn : D.clock (t,D.ref t) ≠ 0)
    (h : D.lift (t,D.ref t) = D.H t) :
    D.clock (t,D.ref t) * (deriv D.H t - D.rate (t,D.ref t)) =
      D.toRow.margin t (D.target t) - D.fee := by
  rw [D.identity _ _ hn,Row.margin]
  simp [Track.point,h,Track.target]

def atRef (T : β → Track) (z : β × ℝ) := (z.2,(T z.1).ref z.2)

lemma Panel.atRef_pack (P : Panel V T) : Pack V (atRef T) ∧
    Tendsto (atRef T) (box V ℝ) (𝓝 0) :=
  ⟨(pack_var V ℝ).prod P.ref_pack.1,tendsto_snd.prodMk_nhds P.ref_pack.2⟩

lemma Panel.atRef_limit (P : Panel V T) :
    Tendsto (fun z : β × ℝ => (z.1,atRef T z)) (box V ℝ) (box V Pair) :=
  tendsto_fst.prodMk P.atRef_pack.2

namespace Strip
variable (S : Strip V T)
include S

lemma clock_pack : Pack V (eval T Track.clock) := S.near.value S.regular S.regular.clock
lemma speed_pack : Pack V (eval T Track.speed) := S.near.value S.regular S.regular.horizontal

lemma discrepancy :
    ∀ᶠ z in box V ℝ, (T z.1).clock (atRef T z) *
      (deriv (T z.1).H z.2 - (T z.1).rate (atRef T z)) ∈ Icc 0 (T z.1).fee := by
  filter_upwards [S.band,S.choice,S.lift_ref,S.atRef_limit.eventually S.moving]
    with z hb hc hl hm
  rw [atRef,(T z.1).identity_ref _ hm hl]
  exact ⟨sub_nonneg.mpr hc.2.le,by
    have h := hb.upper _ hc.1
    unfold rows at h
    linarith only [h]⟩

lemma rate_pack : Pack V (eval T Track.rate) := by
  obtain ⟨M,hM,hm⟩ := S.slow
  obtain ⟨K,_,hk⟩ := pack_bounded (pack_dot S.regular.height)
  have hz := box_zero V ℝ
  apply S.rate.pack (C := K+M)
  filter_upwards [hm,hz.eventually hk,hz.eventually S.discrepancy,S.nonzero] with i hf hh he hn
  have hc : (T i).F * (deriv (T i).H 0 - (T i).rate 0) ∈ Icc 0 (T i).fee := by
    simpa only [atRef,Track.ref_zero] using! he
  have hb : |deriv (T i).H 0 - (T i).rate 0| ≤ M := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
    rw [mul_comm,← abs_mul,abs_of_nonneg hc.1]
    exact hc.2.trans hf
  change |(T i).rate 0| ≤ _
  change |deriv (T i).H 0| ≤ K at hh
  rw [abs_le] at hb hh ⊢
  constructor <;> linarith

end Strip
end Comparison
end STLC3
