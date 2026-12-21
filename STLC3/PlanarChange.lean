/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotDifferential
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

def floor (S : Spot) : Spot := ⟨fun s => ((S.q s).1,(S.q s).2.1,0),S.p⟩

@[simp] lemma floor_x : S.floor.x = S.x := rfl
@[simp] lemma floor_y : S.floor.y = S.y := rfl
@[simp] lemma floor_z : S.floor.z = 0 := rfl

namespace Basic
variable (h : S.Basic)
include h

lemma planar : S.floor.Basic :=
  ⟨h.x_an.prod (h.y_an.prod analyticAt_const),by simp [Spot.floor,h.origin],
    h.dual,h.vertical,h.xp,h.yp,h.narrow,no_size _⟩

lemma plane_change (hf : AnalyticAt ℝ f 0) (hv : grad f eZ 0 = 0) :
    S.eval f - S.atPlane (ground f) ≲ₐ S.x*S.z := by
  obtain ⟨D,hd,hd₀,he⟩ := Average.factor hf
  let J (q : Space) := D (q,q.1,q.2.1,0) eZ
  have ht : AnalyticAt ℝ J 0 :=
    analytic_eval (hd.comp_of_eq (analyticAt_id.prod
      ((analytic_fst _).prod (((analytic_fst _).comp (analytic_snd _)).prod analyticAt_const))) rfl)
      analyticAt_const
  have hj : J 0 = 0 := by change D 0 eZ = 0; rw [hd₀]; exact hv
  have ha : S.eval f - S.atPlane (ground f) = S.eval J * S.z := by
    apply along_eq.mpr
    filter_upwards [(h.tends.prodMk_nhds h.projected).eventually he] with s hs
    let q := S.q s
    change f q - f (q.1,q.2.1,0) = D (q,q.1,q.2.1,0) eZ * q.2.2
    change f q - f (q.1,q.2.1,0) = D (q,q.1,q.2.1,0) (q - (q.1,q.2.1,0)) at hs
    rw [hs,show q - (q.1,q.2.1,0) = q.2.2 • eZ by ext <;> simp [eZ],map_smul,smul_eq_mul,mul_comm]
  rw [ha]
  exact (h.zero ht hj).mul_right _

lemma first_order (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hv : grad f eZ 0 = 0) :
    S.eval f - scalar tiny (grad f eX 0)*S.x ≪ₐ S.x := by
  obtain ⟨J,hj,hj₀,he⟩ := analytic_linear_factor hf hz
  have ha : S.eval f = S.x * S.eval (fun q => J q eX) + S.y * S.eval (fun q => J q eY) +
      S.z * S.eval (fun q => J q eZ) := by
    apply along_eq.mpr
    filter_upwards [h.tends.eventually he] with s hs
    exact hs.trans (gradient_eval _ _ _ _)
  have ht (v : Space) : AnalyticAt ℝ (fun q => J q v) 0 := analytic_eval hj analyticAt_const
  have hx := h.value (ht eX)
  have hh := h.value (ht eZ)
  rw [hj₀] at hx hh
  change _ - scalar tiny (grad f eZ 0) ≪ₐ 1 at hh
  rw [hv,show scalar tiny 0 = 0 from rfl,sub_zero] at hh
  rw [ha,show grad f eX 0 = fderiv ℝ f 0 eX by rfl]
  convert (hx.bounded S.x).add ((h.narrow.mul_bound (h.majorant (ht eY))).add
    (h.height.mul_small hh)) using 1
  ring

lemma pivot_x (C : Lens V) (e : FastLabel F X) (ha : 0 < C.ε*C.U e) :
    S.eval (C.cx e) ∼ₐ scalar tiny (C.stretch e)*S.x := by
  have ht := h.first_order (C.cx_an e) (C.cx_zero e) (C.change_vertical e).1
  rw [C.change_dx] at ht
  exact ht.trans (scalar_factor (C.stretch_pos e ha).ne' _).2

end Basic
end Spot
end FastSector

end STLC3
