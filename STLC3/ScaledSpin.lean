/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchScale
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


lemma Report.area_lower (h : S.Report P) (hv : P.Valid) (hi : d ∈ P.roles)
    (hz : C.unit d S*S.z ≪ₐ S.y) :
    S.x*S.y ≲ₐ C.unit d S*S.spin (C.vector d.1) := by
  rw [spin,mul_sub,mul_left_comm _ S.dx,mul_left_comm _ S.dy,mul_comm S.dy]
  rcases d with ⟨i,_|_⟩
  · have hy : S.y ≲ₐ -C.sign*S.y := by
      rw [neg_mul,Dominated.neg_right]; exact (C.sign_unit _).2
    have ht := h.toBasic.xrate.2.mul (hy.trans (h.l_speed hv hi hz).lower)
    have he := ((h.l_drift hv hi).mul h.toBasic.yrate.1).trans ht
    exact ht.trans he.equivalent_sub.lower
  have ht := ((C.sign_unit _).2.trans (h.d_speed hv hi).lower).mul h.toBasic.yrate.2
  have he := (h.toBasic.xrate.1.mul_faint (h.d_drift hv hi hz)).trans ht
  rw [← Dominated.neg_right,neg_sub]
  exact ht.trans he.equivalent_sub.lower

lemma Cancel.exchange {a b c : Value tiny} (h : S.Cancel Y W a b c) : S.Cancel W Y a c b :=
  ⟨by rw [add_right_comm]; exact h.1,by rw [add_right_comm]; exact h.2⟩

variable {d₁ d₂ : Value tiny}

theorem Frozen.scaled (h : S.Frozen Y d₁ (T*d₁)) (g : S.Frozen W d₂ (T*d₁))
    (hb : S.Basic) (hd : d₁ ≠ 0) (he : d₂ ≲ₐ d₁) (hs : S.x*S.y ≲ₐ d₂*S.spin W) :
    ∃ σ b, S.Cancel Y W σ 1 b ∧ σ*d₁ ≲ₐ 1 ∧ b ≲ₐ 1 ∧ b*S.bracket Y W*d₁ ≲ₐ T := by
  have hn := mul_ne_zero hb.xp.ne' hb.yp.ne'
  have hne : d₂*S.spin W ≠ 0 := fun hh => hn (Dominated.zero (hh ▸ hs))
  obtain ⟨hd',hm⟩ := mul_ne_zero_iff.mp hne
  have hc := (g.cross h).trans hs
  rw [mul_assoc] at hc
  have ht : d₁*S.cross W Y/S.spin W ≲ₐ 1 :=
    (hc.remove_left hd').ratio_bound hm
  have ha := ((h.spin_bound hb).trans hs)
  have hu : d₁*(-S.spin Y/S.spin W) ≲ₐ d₂ := by
    rw [← mul_div_assoc,mul_neg,neg_div,Dominated.neg_left]
    exact ha.div hm
  refine ⟨_,_,(cancel_plane hm Y).exchange,?_,?_,?_⟩
  · rwa [mul_comm,← mul_div_assoc]
  · apply Dominated.remove_left _ hd
    rw [mul_one]
    exact hu.trans he
  have hh := ((hu.mul_left d₁).mul_right (S.bracket Y W)).trans (h.bracket g)
  rw [← mul_assoc] at hh
  apply Dominated.cancel _ hd
  convert hh using 1
  ring

end Spot
end FastSector

end STLC3
