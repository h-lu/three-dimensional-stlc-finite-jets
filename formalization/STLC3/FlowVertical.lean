/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowHeightFace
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

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}


open Monom PolynomialFlow
variable {J : Individual C i} {Φ : ℝ → Space}

lemma z_shape (h : J.Leads S) (hw : S.Fits w) :
    ∃ c : ℝ, ∀ p : Space, 0 < p.1 →
      p.1^(w.ratio L - w.ratio (V.δ w i)) * A.c.eval (p.2.1 / p.1^w.ratio w.y) =
      c * p.1^J.key.1 * p.2.1^J.key.2 := by
  rcases A.face_shape h hw with he|⟨he,hl⟩
  · exact ⟨0,by simp [he]⟩
  refine ⟨J.coeff,fun p hp => ?_⟩
  rw [he,ratio_level hl,add_assoc,add_sub_cancel_left,Real.rpow_add hp,Real.rpow_natCast,
    Real.rpow_mul_natCast hp.le,Polynomial.eval_monomial,div_pow]
  have ht := Real.rpow_pos_of_pos hp (w.ratio w.y)
  field_simp

lemma y_power (δ k : ℕ) (he : δ + w.x*k = w.y) :
    w.ratio w.y - w.ratio δ = (k:ℝ) := by
  have ht := ratio_level (w := w) (δ := δ) (k := k) (l := 0)
    (L := w.y) (by simpa [level] using he)
  nth_rw 1 [ht]
  simp

lemma vertical_shape (hr : AxisChoice.Ready F X) (h : S.Lateral V i) (hb : S.Basic)
    (hw : S.Fits w) (hj : J.Leads S) :
    ∃ c, ∀ p, A.limit p = velocity (V.height i) J.key.1 J.key.2 (C.side i (V.height i)) c p := by
  obtain ⟨c,hc⟩ := A.z_shape hj hw
  refine ⟨c,A.identify ?_ ?_⟩
  · intro p _
    exact analyticAt_const.prod ((analyticAt_const.fun_mul ((analytic_fst _).fun_pow _)).prod
      ((analyticAt_const.fun_mul ((analytic_fst _).fun_pow _)).fun_mul
        (((analytic_fst _).comp (analytic_snd _)).fun_pow _)))
  intro p hp
  obtain ⟨h₁,h₂⟩ := A.up_side hr h hb hw
  rw [A.formula (h.duration hb hw) (.inl rfl) hp,h₁,h₂,hc p hp,
    y_power _ _ (h.index hb hw),Real.rpow_natCast,mul_zero,mul_comm _ (C.side _ _)]
  rfl

end Lens.Model
end FastSector

end STLC3
