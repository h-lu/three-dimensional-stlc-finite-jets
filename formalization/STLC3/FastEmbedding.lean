/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastDifferential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison

open Tame.Preparation
def onSurface (W : Row) (w : Space) : Space := (w.1,w.2 + W.graph w.1)

/-- Recover a two-dimensional zone of the reference surface from a
uniform estimate in the three-dimensional analytic neighbourhood. -/
lemma zone_of_box {W : ℝ → Row} {P : ℝ → Space → Prop}
    (h : ∀ᶠ z in box tiny Space, P z.1 (onSurface (W z.1) z.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in tiny, ∀ p ∈ (W t).zone δ, P t (Duo.point (W t) p) := by
  obtain ⟨δ,hδ,he⟩ := box_bound h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with t ht p hp
  let w : Space := (p.1,0,p.2-(W t).A p.1)
  have hw : ‖w‖ < δ := by
    simp only [w,Prod.norm_def,norm_zero,Real.norm_eq_abs]
    exact max_lt hp.1 (max_lt hδ hp.2)
  have hh : onSurface (W t) w = Duo.point (W t) p := by
    simp [onSurface,w,Row.graph,Duo.point,Row.space]
  rw [← hh]
  exact ht w hw

end Comparison

namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Tame.Preparation
namespace Short
variable {δ' γ : ℝ}

variable {P : Model D v} {U : Sample A H}

variable {hz : X.velocity v 0 = 0} {G : Comparison.Row} {J : Space → State}

open Comparison.Duo

theorem embedding (hv : InCube v) (hz : X.velocity v 0 = 0) (hs : D.Straight)
    (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    Embeds tiny (duo i hv hz) (chart D A) (row P U) (F.point 0 1) (width A) id := by
  intro r δ hr hδ
  obtain ⟨M,hM,hm⟩ := in_box hs v hδ hr
  obtain ⟨_,ht⟩ := relative_place h (relative_pack P U h)
  let Good := fun (t : ℝ) (w : Space) =>
    InBox D v M δ r (place A t w) ∧ Scaled D v A t (row P U t) w ∧
      width A t ≤ 8*‖place A t w‖
  have he : ∀ᶠ z in box tiny Space, Good z.1 (relative P U z) := by
    filter_upwards [ht.eventually hm,ht.eventually P.eq,tendsto_fst.eventually
      (U.eq.filter_mono tiny_le),lower_box P U h] with z hi hv hu hl
    exact ⟨hi,scaled hu.1 hv,hl⟩
  obtain ⟨a,ha,hh⟩ := Comparison.zone_of_box (W := row P U) (P := Good) he
  refine ⟨a,8*M,ha,by positivity,?_⟩
  filter_upwards [hh,tiny_pos] with t h₁ hp
  refine ⟨by positivity,(width_pos A hp).le,hp,fun p hx => (h₁ _ hx).1.small,?_⟩
  intro p hx
  obtain ⟨h₂,h₃,h₄⟩ := h₁ p hx
  exact chart_at hv hz hp hM h₂ h₃ h₄

end Short
end Channel
end MonotoneChart
end STLC3
