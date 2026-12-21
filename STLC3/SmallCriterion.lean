/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxCarrier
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
variable {T : Gauge κ} {B : Set κ}

namespace LocalBox
variable (h : G.LocalBox T o)
include h

lemma calibrated : G.Calibrated T o := by
  refine ⟨h.toFits,?_,?_⟩
  · intro i j u v hu hv he
    rw [he]
    exact h.speed_change i j hu hv _
  intro i u hu ha
  have hb : G.Y (G.l i) 0 = 0 := by
    by_contra he
    exact ha.not_ge one_ne_zero (h.fast_major i hu he)
  refine ⟨?_,h.carrier_small i hu hb ha,?_,(h.jx i hu).trans (h.x_lower i hu)⟩
  · rw [h.scale_one]; exact ha.weak
  rw [h.uscale,h.vscale,mul_div_cancel_left₀ _ h.lateral.pos.ne']
  exact h.x_lower i hu

end LocalBox

namespace Fast
variable (h : G.Fast e o)
include h

/-- Either a fast segment uses a full longitudinal time scale, or its
transverse order times its duration reaches the lateral scale. -/
lemma small_criterion (hs : ∀ T, ¬ G.Calibrated T o)
    (hx : ∀ i u, Inside u → G.x i u ≲ₐ R ∧ R ≲ₐ G.x i u)
    (hy : ∀ i u, Inside u → S ≲ₐ G.y i u) :
    ∃ i, (G.Y (G.l i) 0 ≠ 0 ∧ R ≲ₐ G.duration i) ∨
      S ≲ₐ G.duration i * AxisChoice.size (o (G.l i)) R := by
  obtain ⟨U,V,hr,hw⟩ := h.extents
  obtain ⟨l,t,ht,he⟩ := hr.attained
  have hr' : U ≲ₐ R := by
    rw [← he,Dominated.abs_left]
    exact (hx _ _ (fixed_inside ht)).1
  have hh : R ≲ₐ U := (hx l _ left_in).2.trans (hr.upper _ _ left_in)
  have hw' : S ≲ₐ V := (hy l _ left_in).trans (hw.upper _ _ left_in)
  by_contra! hn
  have hp : G.Sizes o U V :=
    ⟨hr,hw,fun i => ((AxisChoice.size_bound (o (G.l i)) hr').mul_left _).faint
      ((smaller (hn i).2).trans hw')⟩
  obtain ⟨T,hg⟩ := h.box_data hp (fun i hb => (smaller ((hn i).1 hb)).trans hh)
  exact hs T hg.calibrated

lemma large_segment (hs : ∀ T, ¬ G.Calibrated T o)
    (hx : ∀ i u, Inside u → G.x i u ≲ₐ R ∧ R ≲ₐ G.x i u)
    (hy : ∀ i u, Inside u → S ≲ₐ G.y i u)
    (d : κ → Value tiny) (hd : ∀ b, G.Y b 0 ≠ 0 → d b ≲ₐ R)
    (ho : ∀ b, d b * AxisChoice.size (o b) R ≲ₐ S) (hp : 0 < S) :
    ∃ i, d (G.l i) ≲ₐ G.duration i := by
  obtain ⟨i,hi⟩ := h.small_criterion hs hx hy
  refine ⟨i,?_⟩
  rcases hi with ⟨hb,ht⟩|ht
  · exact (hd _ hb).trans ht
  apply ((ho _).trans ht).cancel
  intro he
  rw [he,mul_zero] at ht
  exact hp.ne' ht.zero

end Fast
end Transport.FlowWord

end STLC3
