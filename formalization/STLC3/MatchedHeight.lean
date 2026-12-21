/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MatchedPlane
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

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

variable {d : Label m × Bool}

lemma Report.profile_major (h : S.Report P) (hv : P.Valid)
    (ht : ∀ d ∈ P.roles, C.unit d S*S.atPlane (C.G d.1) ≲ₐ R) : P.G S ≲ₐ R := by
  by_cases he : P.key = 0
  · simp only [Pattern.G,he,↓reduceIte]
    exact no_size _
  obtain ⟨d,hd,hc⟩ := P.realized he (fun _ hh => hv.speed hh)
  have hh := (h.scaled hd)
  unfold Pattern.Scaled at hh
  have hn := scalar_factor hc (P.G S)
  exact hn.2.trans ((hh.trans hn.2).close.2.trans (ht _ hd))

lemma Report.calibrated (h : S.Report P) (hv : P.Valid)
    (ht : P.G S ≲ₐ R) (hh : P.G S ≍ₐ R → P.a = 0) :
    C.l₀ C.carrier S*S.atPlane (C.G C.carrier) ≪ₐ R := by
  have he := h.scaled hv.carrier
  by_cases hn : R ≲ₐ P.G S
  · have hz := P.B_carrier hv.ready (h.lateral hv.carrier).1 (hh ⟨ht,hn⟩)
    change C.l₀ C.carrier S*S.atPlane (C.G C.carrier) -
      scalar tiny (P.B C.carrier)*P.G S ≪ₐ P.G S at he
    rw [hz,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at he
    exact he.trans ht
  exact he.bound.faint (smaller hn)

variable {Q : Pattern (C.pivot e)}
namespace Matched
variable (h : S.Matched P e Q)
include h

def dyZ (S : Spot) (C : Lens V) (e : FastLabel F X) (i : Label m) :=
  S.floor.vy (C.vector i) * S.floor.eval (grad (C.cz e) eY)

lemma shear (hd : d ∈ P.roles) : C.unit d S*dyZ S C e d.1 ≲ₐ (S.slide C e).z := by
  have ht := h.z_control.2.2
  rw [h.toBasic.ground_y (C.cz_an e)] at ht
  rw [dyZ,← mul_assoc]
  exact ((h.speed_bound hd).mul_right _).trans ht

lemma shift (hd : d ∈ P.roles) (hg : P.G S ≲ₐ R) (hz : (S.slide C e).z ≲ₐ R) :
    C.unit d S*(S.slide C e).atPlane ((C.pivot e).G d.1) -
      (C.unit d S*S.atPlane (C.G d.1) + C.unit d S*dyZ S C e d.1) ≪ₐ R := by
  rw [dyZ,← mul_assoc]
  exact h.change_climb _ (h.unit h.valid hd) (h.long_bound hd)
    ((h.rise_bound hd).trans hg) hg hz

lemma major (hg : P.G S ≲ₐ R) (hz : (S.slide C e).z ≲ₐ R) :
    Q.G (S.slide C e) ≲ₐ R := by
  apply h.next.profile_major h.approval
  intro d hd
  rw [h.roles] at hd
  exact ((h.time hd).upper.mul_right _).trans
    (add_diff (h.shift hd hg hz).weak (((h.rise_bound hd).trans hg).add ((h.shear hd).trans hz)))

end Matched
end Spot
end FastSector

end STLC3
