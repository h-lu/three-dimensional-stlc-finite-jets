/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AngularTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y u r : ℝ} {q p : Space} {t : ℕ}

lemma dot3_rate {f g : ℝ → Space} (hf : HasDerivAt f p r) (hg : HasDerivAt g q r) :
    HasDerivAt (fun a => dot3 (f a) (g a)) (dot3 p (g r) + dot3 (f r) q) r := by
  have h₁ := (fst3.hasFDerivAt.comp_hasDerivAt r hg).mul (fst3.hasFDerivAt.comp_hasDerivAt r hf)
  have h₂ := (snd3.hasFDerivAt.comp_hasDerivAt r hg).mul (snd3.hasFDerivAt.comp_hasDerivAt r hf)
  have h₃ := (trd3.hasFDerivAt.comp_hasDerivAt r hg).mul (trd3.hasFDerivAt.comp_hasDerivAt r hf)
  convert! (h₁.add h₂).add h₃ using 1
  simp [dot3,fst3,snd3,trd3]
  ring

lemma generator_fixed (t : ℕ) (ν : ℝ) (q : Space) :
    H t 0 (generator ν q) = generator ν q := by simp [H_eq,generator]


namespace Piece
variable {D E : Piece} {A B : Mode} {Y W : Space → Space}
namespace Laws
variable (h : D.Laws t Y)
include h

lemma dual_deriv (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt D.p (deriv D.p r) r :=
  (h.dual r hr).differentiableAt.hasDerivAt

lemma moment_rate (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y) :
    HasDerivAt (D.work ν) (D.τ * (d*D.pay Y r - m*(Y (D.q r)).2.2)) r := by
  have ht := (h.qx hr).prodMk (((h.qy hr).const_mul ν).prodMk (hasDerivAt_const r (0:ℝ)))
  have he := h.adjoint r hr (generator ν (D.q r))
  rw [generator_fixed,ha.euler (h.height _ hr) (h.x _ hr)] at he
  convert! dot3_rate (h.dual_deriv hr) ht using 1
  change _ = dot3 (deriv D.p r) (generator ν (D.q r)) + _
  rw [he]
  simp only [pay,dot3,h.unit _ hr]
  ring

lemma payment_rate (hr : r ∈ Icc (0:ℝ) 1) (hw : AnalyticAt ℝ W (D.q r)) :
    HasDerivAt (D.pay W)
      (D.τ * dot3 (D.p r) (comm t Y W (D.q r))) r := by
  have hd := hw.differentiableAt.hasFDerivAt.comp_hasDerivAt r (h.motion r hr)
  convert! dot3_rate (h.dual_deriv hr) hd using 1
  rw [h.adjoint r hr,map_smul,dot3_smul,comm,dot3_sub,Function.comp_apply]
  ring

end Laws
end Piece
end FastSector

end STLC3
