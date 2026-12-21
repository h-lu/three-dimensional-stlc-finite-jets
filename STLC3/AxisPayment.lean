/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScalePayment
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

namespace Basic
variable (h : S.Basic)
include h


lemma vx_lead (C : Lens V) (i : Label m) (hx : a*S.px ≲ₐ R) :
    a*S.vx (C.vector i)*S.px - a*scalar tiny (C.U i)*S.px ≪ₐ R := by
  rw [← sub_mul,← mul_sub,mul_right_comm]
  exact hx.mul_small (h.value (C.u_an i))

lemma vy_lead (C : Lens V) (hr : AxisChoice.Ready F X) (i : Label m)
    (hy : a*S.Yp ≪ₐ R) (hz : a*S.z ≪ₐ R)
    (hs : a*S.size V i*S.py ≲ₐ R) :
    a*S.vy (C.vector i)*S.py - a*(scalar tiny (C.side i (V.height i))*S.size V i)*S.py ≪ₐ R := by
  apply (h.off_y C i hy hz).step
  have ht : Tendsto (fun s => (S.q s).1) (tiny : Filter ℝ) (𝓝 0) :=
    (continuous_fst.tendsto _).comp h.tends
  cases ho : V.order i with
  | none =>
    rw [along_eq.mpr ((ht.eventually (C.axis_zero hr ho)).mono fun _ hu => hu.1),size,ho]
    change a*0*S.py - a*(_*0)*S.py ≪ₐ R
    rw [mul_zero,zero_mul,mul_zero,mul_zero,zero_mul,sub_self]
    exact no_cost _
  | some k =>
    obtain ⟨ha,hb⟩ := C.side_lead hr ho
    have he := (((eval_equiv hb ha ht).mul_left a).mul_right S.py).error
    rw [size,ho,V.height_eq ho]
    apply he.trans
    rw [mul_left_comm,mul_assoc]
    exact ((scalar_size _ _).bounded _).trans (by rwa [size,ho] at hs)

end Basic

lemma Report.scaled_height (h : S.Report P₀) (hd : d ∈ P₀.roles)
    (hg : P₀.G S ≲ₐ R) (hz : C.unit d S*S.z ≪ₐ R) :
    C.unit d S*S.vz (C.vector d.1)*S.pz - scalar tiny (P₀.main d)*P₀.G S ≪ₐ R :=
  h.toBasic.pay_z C hz (Faint.trans (h.scaled hd) hg) (((scalar_size _ _).bounded _).trans hg)

end Spot
end FastSector

end STLC3
