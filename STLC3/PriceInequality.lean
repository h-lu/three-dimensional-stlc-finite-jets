/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceInquiry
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


namespace Lens

def ceiling (C : Lens V) (i k j : Label m) :=
  (C.speed (k,true))⁻¹ + C.weight i j + C.weight k j

def Cheap (C : Lens V) (K : ℝ) :=
  ∀ i k j, C.speed (i,true) ≠ 0 →
    C.ceiling i k j / K < (C.speed (i,true))⁻¹

lemma cheap (C : Lens V) : ∀ᶠ K : ℝ in atTop, C.Cheap K := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_gt_atTop (C.ceiling i k j*C.speed (i,true)),
    eventually_gt_atTop (0:ℝ)] with K hK hK' hi
  rw [inv_eq_one_div,div_lt_div_iff₀ hK' (lt_of_le_of_ne (C.speed_nn _) hi.symm),one_mul]
  exact hK

end Lens
end FastSector
namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Inquiry
variable (h : S.Inquiry P₀ i j T a R) {l : Label m}
include h


lemma measured (hl : (l,true) ∈ P₀.roles) :
    Slack |S.P C - (scalar tiny (P₀.A l)*P₀.G S - C.d₀ l S*S.pay (C.vector l))|
      (scalar tiny (C.weight l j)*(a*S.x)) R := by
  have hx := h.d_err h.valid hl h.p_bound
  have hz := h.scaled_height hl h.profile (h.z_err' hl)
  have he : S.P C - (scalar tiny (P₀.A l)*P₀.G S - C.d₀ l S*S.pay (C.vector l)) -
      C.d₀ l S*S.vy (C.vector l)*S.py ≪ₐ R := by
    change C.d₀ l S*S.vz (C.vector l)*S.pz - scalar tiny (P₀.A l)*P₀.G S ≪ₐ R at hz
    rw [pay]
    convert hx.add hz using 1
    ring
  exact (Slack.abs_error he le_rfl).trans (h.y_estimate hl)

lemma compare (hl : (l,true) ∈ P₀.roles) (hy : -a ≤ S.pay (C.vector l)) :
    Slack (scalar tiny (P₀.A i - P₀.A l)*P₀.G S + scalar tiny (C.speed (i,true))⁻¹*(T*S.x))
      (scalar tiny (C.ceiling i l j)*(a*S.x)) R := by
  obtain ⟨e,he,hi⟩ := h.measured h.member
  obtain ⟨u,hu,hk⟩ := h.measured hl
  rw [h.pay] at hi
  have hm : 0 < C.d₀ l S := h.weight h.valid hl
  have hh := mul_le_mul_of_nonneg_left hy hm.le
  have ht (d : Label m) : C.d₀ d S = scalar tiny (C.speed (d,true))⁻¹ * S.x := by
    rw [C.d_eq,div_eq_inv_mul]
    rfl
  rw [ht] at hi hk hh
  refine ⟨e+u,he.add hu,?_⟩
  have hc : scalar tiny (C.ceiling i l j) = scalar tiny (C.speed (l,true))⁻¹ +
      scalar tiny (C.weight i j) + scalar tiny (C.weight l j) := rfl
  rw [hc,show scalar tiny (P₀.A i-P₀.A l) = scalar tiny (P₀.A i)-scalar tiny (P₀.A l) from rfl]
  linarith only [(abs_le.mp hi).1,(abs_le.mp hk).2,hh]

end Inquiry
end Spot
end FastSector

end STLC3
