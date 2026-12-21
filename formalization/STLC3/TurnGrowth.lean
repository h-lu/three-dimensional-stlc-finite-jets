/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialBudget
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

variable {N a b : Value tiny} {E : Spot}

variable {p : Label m} {K : ℝ}

lemma radial_growth (h : S.Report P) (hv : P.Valid) (hi : (i,true) ∈ P.roles)
    (hp : (p,true) ∈ P.roles) (hk : C.Room K P.spread)
    (ht : 0 < T) (hm : scalar tiny K*T < M) :
    scalar tiny P.spread*(T*C.d₀ i S) < M*C.d₀ p S := by
  have he := mul_lt_mul_of_pos_right (hk.compare (hv.speed hi) (hv.speed hp) ht hm) h.xp
  rw [mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div] at he
  rw [C.d_eq,C.d_eq,← mul_div_assoc,← mul_div_assoc M]
  exact he

lemma overspend (hb : 0 < P.b) (ht : 0 < T) (hm : 0 < M)
    (hr : R ≲ₐ M) (hc : scalar tiny P.spread*T < M)
    (he : P.coefY*M+D.torque P j-(P.coefY*T+S.torque P j) ≪ₐ R)
    (hg : P.G S ≲ₐ R) (hd : Under (P.G D) (P.G S))
    (hu : Slack (S.torque P j) (scalar tiny P.rateCap*T) R) : False := by
  have hp : 0 ≤ scalar tiny P.rateCap := scalar_le.mpr P.cap_nn
  have hh := torque_loss hg hd hu (mul_nonneg hp ht.le)
  have hs : Slack (P.coefY*M) ((P.coefY+scalar tiny P.rateCap)*T) R := by
    obtain ⟨a,ha,hl⟩ := hh
    obtain ⟨b,hb,hr⟩ := Slack.of_error he
    exact ⟨a+b,ha.add hb,by rw [add_mul]; linarith⟩
  have hlo : 1 ≤ P.coefY := scalar_le.mpr (show (1:ℝ) ≤ P.b by exact_mod_cast hb)
  have hx := (hs.scale (hr.trans (below hm.le (le_mul_of_one_le_left hm.le hlo)))).twice (mul_pos (Pattern.cy_pos hb) hm).le
  have hu' : scalar tiny P.spread = 2*(P.coefY+scalar tiny P.rateCap) := rfl
  rw [hu',mul_assoc] at hc
  exact hc.not_ge ((le_mul_of_one_le_left hm.le hlo).trans hx)

end Spot
end FastSector

end STLC3
