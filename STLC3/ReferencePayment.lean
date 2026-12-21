/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndividualReading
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

variable {J : Individual C j}

lemma _root_.STLC3.FastSector.Lens.reference_d (C : Lens V) (S : Spot) :
    C.d₀ V.ref.val S = S.x := by
  have he : C.U V.ref.val = C.ε := congrArg Prod.fst C.ref_vector.self_of_nhds
  rw [C.d_eq,he,show |C.ε| = 1 from Fan.sign_abs _,show scalar tiny 1 = 1 from rfl,div_one]

lemma Basic.reference_zero (h : S.Basic) (C : Lens V) :
    S.atPlane (C.G V.ref.val) = 0 :=
  along_eq.mpr ((h.projected.eventually C.ref_vector).mono
    fun _ hh => congrArg (fun q : Space => q.2.2) hh)

lemma Basic.reference_pay (h : S.Basic) (C : Lens V) :
    S.pay (C.vector V.ref.val) = C.sign*S.px := by
  apply along_eq.mpr
  filter_upwards [h.tends.eventually C.ref_vector] with s hs
  change (C.vector V.ref.val (S.q s)).1 * (S.p s).1 +
    (C.vector V.ref.val (S.q s)).2.1 * (S.p s).2.1 +
    (C.vector V.ref.val (S.q s)).2.2 * (S.p s).2.2 = C.ε * (S.p s).1
  simp [hs]

lemma Basic.reference_bracket (h : S.Basic) (C : Lens V) (Y : Space → Space) :
    S.bracket Y (C.vector V.ref.val) = -C.sign*S.pay (push Y eX) := by
  have ht : C.vector V.ref.val =ᶠ[𝓝 0] (fun _ => (C.ε,0)) := C.ref_vector
  have hh : fderiv ℝ (C.vector V.ref.val) =ᶠ[𝓝 0] fderiv ℝ (fun _ : Space => ((C.ε,0) : Space)) := ht.fderiv
  have hu : S.pairVs Y (C.vector V.ref.val) = 0 := by
    apply along_eq.mpr
    filter_upwards [h.tends.eventually hh] with s hs
    change dot3 (S.p s) (fderiv ℝ (C.vector V.ref.val) (S.q s) (Y (S.q s))) = 0
    simp [hs,dot3]
  rw [bracket,hu,zero_sub,neg_mul]
  congr 1
  apply along_eq.mpr
  filter_upwards [h.tends.eventually C.ref_vector] with s hs
  change dot3 (S.p s) (fderiv ℝ Y (S.q s) (C.vector V.ref.val (S.q s))) =
    C.ε * dot3 (S.p s) (fderiv ℝ Y (S.q s) eX)
  rw [hs,show (C.ε,(0:ℝ × ℝ)) = C.ε • eX by ext <;> simp [eX],map_smul]
  simp only [dot3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma Charged.reference_P (h : S.Charged P i true T) (hi : i = V.ref.val) :
    S.P C = T*S.x := by
  have he := h.pay
  rw [hi,h.toBasic.reference_pay] at he
  rw [Spot.P,Xp,neg_mul,mul_left_comm _ S.x,he,mul_neg,neg_neg,mul_comm]

end Spot
end FastSector

end STLC3
