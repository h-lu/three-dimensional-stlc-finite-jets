/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowVertical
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

/-- The thin interval case after the horizontal alternatives and the
possibility of staying at a point have been separated. -/
structure Band (D : Row) (t : ℝ) : Prop where
  inside : D.A t ∈ D.band t
  lower : ∀ x ∈ D.band t, D.d t/2 ≤ D.margin t x
  upper : ∀ x ∈ D.band t, D.margin t x ≤ 2*D.fee
  left : D.margin t (D.lo t) ≤ 3/4*D.fee
  right : D.margin t (D.hi t) ≤ 3/4*D.fee

lemma Band.distance {D : Row} (h : Band D t) (hx : x ∈ D.band t) :
    |x-D.A t| ≤ D.width t := by
  have ha := h.inside
  unfold Row.band at hx ha
  rw [abs_le,Row.width]
  constructor <;> linarith [ha.1,ha.2,hx.1,hx.2]

def rows (T : β → Track) (r : β) := (T r).toRow

def width (T : β → Track) (z : β × ℝ) := (rows T z.1).width z.2

structure Strip (V : Ultrafilter β) (T : β → Track) : Prop extends Panel V T where
  regular : Region V (rows T)
  fee : ∀ᶠ i in V, 0 < (T i).fee
  close : ∀ᶠ i in V, |(T i).gap| ≤ |(T i).H 0|
  band : ∀ᶠ z in box V ℝ, Band (rows T z.1) z.2
  choice : ∀ᶠ z in box V ℝ, (T z.1).target z.2 ∈ (rows T z.1).band z.2 ∧
    (T z.1).fee < (rows T z.1).margin z.2 ((T z.1).target z.2)
  narrow : Tendsto (width T) (box V ℝ) (𝓝 0)
  slow : ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in V, (T i).fee ≤ M*|(T i).F|

namespace Strip
variable (S : Strip V T)
include S

lemma centre_close : Tendsto (fun i => (T i).C 0 - (T i).A 0) (V : Filter β) (𝓝 0) := by
  have h := box_zero V ℝ
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (S.narrow.comp h)
  filter_upwards [h.eventually S.band,h.eventually S.choice] with i hi hc
  simpa [Real.norm_eq_abs,Track.target,rows] using! hi.distance hc.1

lemma gap_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in V, |(T i).gap| ≤ C := by
  obtain ⟨C,hC,hh⟩ := pack_bounded S.regular.height
  exact ⟨C,hC,(S.close.and ((box_zero V ℝ).eventually hh)).mono fun _ h => h.1.trans h.2⟩

lemma beta : Pack V (eval T Track.B) := by
  obtain ⟨_,_,hc⟩ := S.gap_bound
  apply (S.regular.height.sub (S.offset.pack hc)).congr
  exact Eventually.of_forall fun _ => by simp [eval,Track.offset,rows]

lemma graph : Pack V (eval T Track.lift) := by
  obtain ⟨_,_,hc⟩ := S.gap_bound
  have ha := pack_fst V ℝ ℝ
  have hb := pack_comp S.beta ha (pack_input ha (Eventually.of_forall fun _ => rfl))
  exact hb.add ((pack_scalar Pair (a := fun i => (T i).gap) hc).mul
    ((pack_const V Pair 1).add (pack_snd V ℝ ℝ)))

lemma level : Pack V (eval T Track.C) := by
  obtain ⟨C,hC,h⟩ := pack_bounded S.regular.position
  apply S.position.pack (C := 1+C)
  filter_upwards [S.centre_close.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1),
    (box_zero V ℝ).eventually h] with i hi ha
  change |(T i).C 0| ≤ _
  have hh := abs_add_le ((T i).C 0 - (T i).A 0) ((T i).A 0)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hi.le ha)

lemma near : Near V (rows T) (fun z : β × Pair => z.2.1) (fun z => (T z.1).point z.2) := by
  apply Near.of_center S.regular (pack_fst V ℝ ℝ) (S.graph.prod S.level)
    (Eventually.of_forall fun _ => rfl)
  have ht := (tendsto_const_nhds (x := (0:ℝ)) (f := (V : Filter β))).prodMk_nhds S.centre_close
  exact ht.congr' (Eventually.of_forall fun _ => by
    ext <;> simp [eval,Row.graph,rows])

end Strip
end Comparison
end STLC3
