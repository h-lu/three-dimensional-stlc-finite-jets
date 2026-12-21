/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

namespace Fits
variable (h : G.Fits T o)
include h

lemma second_row (i : Fin n) (hu : Inside u) (v : ℝ → State) :
    along tiny (fun s => ((T.site G i u).B s).ψ (v s)) =
      T.V * along tiny (G.F.Y₁ ∘ v) / G.jy i u := by
  rw [← h.vp]
  apply along_eq.mpr
  filter_upwards [h.axes i hu] with s hs
  change row G.F ((T.site G i u).B s).E.v ((T.site G i u).B s).J (v s) =
    unitFn T.V s * G.F.Y₁ (v s) / G.F.Y₁ (G.J i u s)
  rw [hs.1,hs.2,row_eq,G.F.det_eq,G.F.det_eq]
  simp only [G.F.xx,G.F.yx,G.F.stretch_y,one_mul,zero_mul,sub_zero]
  rw [div_div_eq_mul_div,mul_comm]

lemma first_row (i : Fin n) (hu : Inside u) (v : ℝ → State) :
    along tiny (fun s => ((T.site G i u).B s).π (v s)) =
      along tiny (G.F.X₁ ∘ v) -
      G.jx i u / T.U * along tiny (fun s => ((T.site G i u).B s).ψ (v s)) := by
  rw [h.second_row i hu,← h.up,← h.vp]
  have hy : ∀ᶠ s in tiny, G.F.Y₁ (G.J i u s) ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun he => h.jy_ne i hu (along_eq.mpr he)
  apply along_eq.mpr
  filter_upwards [h.axes i hu,hy] with s hs ht
  change row G.F ((T.site G i u).B s).J ((T.site G i u).B s).E.v (v s) =
    G.F.X₁ (v s) - G.F.X₁ (G.J i u s) / unitFn T.U s *
      (unitFn T.V s * G.F.Y₁ (v s) / G.F.Y₁ (G.J i u s))
  rw [hs.1,hs.2,row_eq,G.F.det_eq,G.F.det_eq]
  simp only [G.F.xx,G.F.yx,G.F.stretch_x,G.F.stretch_y,mul_one,mul_zero,zero_sub]
  field_simp [(unit_pos T.U s).ne',(unit_pos T.V s).ne']
  ring

lemma psi_bound (i : Fin n) (hu : Inside u) :
    (T.site G i u).ψ ≲ₐ T.V/T.S := by
  have hv (v : State) : along tiny (fun s => ((T.site G i u).B s).ψ v) ≲ₐ T.V/T.S := by
    rw [h.second_row i hu (fun _ => v)]
    exact ((Dominated.mul_bound (same T.V) (scalar_size tiny (G.F.Y₁ v))).divisor
      (h.jy_ne i hu)).trans ((h.jy_unit i hu).divisor_swap h.lateral.pos.ne' (h.jy_ne i hu) _)
  exact G.F.axis_bound (hv _) (hv _) (hv _)

lemma pi_bound (i : Fin n) (hu : Inside u) :
    (T.site G i u).π ≲ₐ 1 + |G.jx i u/T.U * (T.V/T.S)| := by
  have hv (v : State) : along tiny (fun s => ((T.site G i u).B s).π v) ≲ₐ
      1 + |G.jx i u/T.U * (T.V/T.S)| := by
    rw [h.first_row i hu (fun _ => v)]
    refine Dominated.sub ((scalar_size tiny (G.F.X₁ v)).trans (first zero_le_one (abs_nonneg _))) ?_
    exact (Dominated.abs_right.mpr (((mag_row (h.psi_bound i hu) (mag_const v)).mul_left _))).trans
      (last zero_le_one (abs_nonneg _))
  exact G.F.axis_bound (hv _) (hv _) (hv _)

end Fits
end Transport.FlowWord

end STLC3
