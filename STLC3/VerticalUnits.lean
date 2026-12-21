/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalMoment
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

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Charged
variable (h : S.Charged P₀ i false T)
include h


lemma l_speed (hz : S.z ≪ₐ S.x^V.height i) :
    C.l₀ i S * S.vy (C.vector i) ∼ₐ (-C.sign)*S.y := by
  have hh := h.lateral h.member
  have he := (h.toBasic.transverse C h.valid.ready hh.1 hh.2.1 hz).mul_left (C.l₀ i S)
  have hn := (Lens.speed_pos (h.valid.speed h.member)).ne'
  have ha : scalar tiny (C.side i (V.height i)) =
      scalar tiny (C.speed (i,false))*(-C.sign) :=
    congrArg (scalar tiny) (h.valid.side_sign h.member)
  rw [ha,← mul_assoc,← mul_assoc,C.l_eq,← C.speed_v,div_mul_cancel₀ _ hn,
    mul_right_comm _ (-C.sign),div_mul_cancel₀ _ (pow_ne_zero _ h.xp.ne'),mul_comm S.y] at he
  exact he

end Charged
end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i false M T)
include L


lemma vclass : D.VClass V i (V.height i) :=
  Spot.Lateral.leg fun _ hu => (L.charged _ hu).lateral L.member

lemma direct_y : Direct (-C.ε) (fun u => (D.spot u).y) :=
  L.vertical_direct L.vclass (left_mem_Icc.mpr zero_le_one) (L.low _ (left_mem_Icc.mpr zero_le_one))

lemma fix_x (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (D.spot u).x ∼ₐ (D.spot v).x := L.vertical_fixed L.vclass hu hv

lemma height_small (hu : u ∈ Icc (0:ℝ) 1) :
    (D.spot u).z ≪ₐ (D.spot u).x^V.height i :=
  (L.vertical_bounds L.vclass hu (L.low _ hu) hu).2

lemma lateral_price (hu : u ∈ Icc (0:ℝ) 1) : T*C.l₀ i (D.spot u) ≲ₐ (D.spot u).y := by
  have hp := (L.vertical_bounds L.vclass hu (L.low _ hu) hu).1
  have hh := hp.mul (L.valid.l_size L.member (D.spot u)).1
  rwa [mul_comm ((D.spot u).x^_),div_mul_cancel₀ _ (pow_ne_zero _ (L.basic _ hu).xp.ne')] at hh

lemma lateral_time (hu : u ∈ Ioo (0:ℝ) 1) : D.time ≲ₐ C.l₀ i (D.spot u) := by
  have hw := Ioo_subset_Icc_self hu
  have hh := (L.vertical_speed L.vclass hw (L.low _ hw)).2 u hw
  have he := L.lateral.middle (fun _ hv => (hh _ hv).1.mul_left _)
    (fun _ hv => (L.basic _ hv).yp) hu
  have ht := (scalar_factor (C.side_lead L.valid.ready L.vclass.1).1
    ((D.spot u).x^V.height i)).2
  exact (((ht.mul_left _).trans he).into_ratio (pow_ne_zero _ (L.basic _ hw).xp.ne')).trans
    (L.valid.l_size L.member _).2

end Phase
end Leg
end FastSector

end STLC3
