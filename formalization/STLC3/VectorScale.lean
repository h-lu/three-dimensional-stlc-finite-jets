/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
open Tame.Preparation
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : ℝ → E} {x : E} {k n : ℕ} {M N : Value tiny}

variable {a b : ℝ → ℝ} {h : ℝ → E} {L : ℝ → E →L[ℝ] H}

omit [NormedSpace ℝ E] in
section

lemma mag_diff_eq (h : f =ᶠ[tiny] g) : mag tiny (fun s => f s-g s) = 0 :=
  along_eq.mpr (h.mono fun s hs => by change ‖f s-g s‖ = 0; rw [hs,sub_self,norm_zero])

lemma mag_triangle (f g : ℝ → E) :
    mag tiny f ≲ₐ mag tiny g + mag tiny (fun s => f s-g s) := by
  have hh := mag_add tiny g (fun s => f s-g s)
  simp only [add_sub_cancel] at hh
  exact below (mag_nn _ _) hh

lemma mag_close (h : mag tiny (fun s => f s-g s) ≪ₐ mag tiny f) :
    mag tiny f ≲ₐ mag tiny g := (mag_triangle f g).absorb h

lemma mag_step (a : mag tiny (fun s => f s-g s) ≪ₐ M)
    (b : mag tiny (fun s => g s-h s) ≪ₐ M) :
    mag tiny (fun s => f s-h s) ≪ₐ M := by
  have he := (below (mag_nn _ _) (mag_add tiny (fun s => f s-g s) (fun s => g s-h s))).faint
    (a.add b)
  simpa only [sub_add_sub_cancel] using he

lemma mag_rev (a : mag tiny (fun s => f s-g s) ≪ₐ M) :
    mag tiny (fun s => g s-f s) ≪ₐ M := by
  rwa [show mag tiny (fun s => g s-f s) = mag tiny (fun s => f s-g s) from
    along_eq.mpr (Eventually.of_forall fun s => norm_sub_rev ..)]

lemma mag_faint_sum (a : mag tiny f ≪ₐ M) (b : mag tiny g ≪ₐ M) :
    mag tiny (fun s => f s+g s) ≪ₐ M :=
  (below (mag_nn _ _) (mag_add tiny _ _)).faint (a.add b)

lemma mag_faint_sub (a : mag tiny f ≪ₐ M) (b : mag tiny g ≪ₐ M) :
    mag tiny (fun s => f s-g s) ≪ₐ M :=
  (below (mag_nn _ _) (mag_sub tiny _ _)).faint (a.add b)

end

lemma smul_bound (ha : along tiny a ≲ₐ M) (hf : mag tiny f ≲ₐ N) :
    mag tiny (fun s => a s • f s) ≲ₐ M*N := by
  rw [mag_smul]
  exact (Dominated.abs_left.mpr ha).mul hf

lemma smul_small (ha : along tiny a ≪ₐ 1) (hf : mag tiny f ≲ₐ N) :
    mag tiny (fun s => a s • f s) ≪ₐ N := by
  rw [mag_smul]
  exact ((Faint.abs_left.mpr ha).bounded _).trans hf

lemma cancel_vector (ha : M ≲ₐ along tiny a) (hz : M ≠ 0)
    (he : mag tiny (fun s => a s • f s) ≲ₐ N*M) : mag tiny f ≲ₐ N := by
  rw [mag_smul,mul_comm] at he
  exact (((Dominated.abs_right.mpr ha).mul_left _).trans he).cancel hz

lemma fixed_map (T : E →L[ℝ] H) (h : mag tiny f ≲ₐ M) :
    mag tiny (fun s => T (f s)) ≲ₐ M :=
  (below (mag_nn _ _) (mag_apply tiny (fun _ => T) _)).trans ((mag_const T).unit_mul h)

lemma fixed_row (T : E →L[ℝ] ℝ) (h : mag tiny f ≲ₐ M) :
    along tiny (fun s => T (f s)) ≲ₐ M := mag_clm (mag_const T) h

lemma small_map (hl : mag tiny L ≲ₐ 1) (hf : mag tiny f ≪ₐ M) :
    mag tiny (fun s => L s (f s)) ≪ₐ M :=
  (below (mag_nn _ _) (mag_apply tiny _ _)).faint ((hl.bounded _).faint hf)

end Scale
end STLC3
