/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

variable {o : State}

lemma split_horizontal (F : Frame) (x : State) :
    x = F.horizontal (F.P x) + F.Z x • F.point 0 1 := by
  simp only [Frame.horizontal_apply,Frame.point,← map_smul,← map_add]
  simpa [Frame.point] using (F.point_coord x).symm

lemma small_vector {p : ℝ → Axis} {x : ℝ → State} {F : Frame}
    (hp : mag tiny p ≲ₐ 1) (hz : 1 ≲ₐ along tiny (fun s => p s (F.point 0 1)))
    (hx : mag tiny (fun s => F.P (x s)) ≪ₐ M)
    (he : along tiny (fun s => p s (x s)) ≪ₐ M) : mag tiny x ≪ₐ M := by
  let y (s : ℝ) := F.horizontal (F.P (x s))
  have hy : mag tiny y ≪ₐ M := small_map (mag_const F.horizontal) hx
  have ht := small_map hp hy
  rw [mag_real,Faint.abs_left] at ht
  have hu : x = fun s => y s + F.Z (x s) • F.point 0 1 :=
    funext fun s => split_horizontal F (x s)
  have hq : along tiny (fun s => p s (x s)) - along tiny (fun s => p s (y s)) =
      along tiny (fun s => F.Z (x s))*along tiny (fun s => p s (F.point 0 1)) := by
    rw [← along_sub,← along_mul]
    apply along_eq.mpr
    refine Eventually.of_forall fun s => ?_
    rw [congrArg (p s) (split_horizontal F (x s)),map_add,map_smul,smul_eq_mul,add_sub_cancel_left]
  have hd := he.sub ht
  rw [hq] at hd
  have hh := (hz.mul_left _).faint hd
  rw [mul_one] at hh
  rw [hu]
  refine mag_faint_sum hy ?_
  rw [mag_smul]
  exact (Faint.abs_left.mpr hh).mul_bound (mag_const _)

namespace Maximum
variable (H : G.Maximum a o M)
include H

lemma error_small (hf : G.charge ≪ₐ M) (i : Fin n) (hu : Inside u) (b : κ)
    (hd : G.det i u (G.Y b) ≪ₐ G.radius a*M) :
    G.err o i u (G.Y b) ≪ₐ G.radius a*M := by
  apply small_vector (H.slow.dual_bound i hu) (H.slow.vertical_unit i hu)
  · simp_rw [Skew.project]
    rw [mag_smul,along_neg,abs_neg]
    exact (Faint.abs_left.mpr hd).mul_bound (mag_const _)
  simp only [skew,map_sub,map_smul,smul_eq_mul,along_sub,along_mul]
  exact ((fixed_row _ (H.slow.column_size i hu)).mul_faint (H.payments_small hf i hu b)).sub
    ((fixed_row _ (Skew.field_bound (H.slow.limit i hu) (H.slow.field b)
      (H.slow.slow b) |>.trans (H.slow.size i hu))).mul_faint
      ((H.slow.charge_bound i hu).2.faint hf))

lemma reference : ∃ b i, ∃ w ∈ Icc (0:ℝ) 1,
    G.radius a*M ≲ₐ G.det i (fun _ => w) (G.Y b) := by
  by_contra! hh
  have hz := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := ((H.slow.plane.mul_right _).trans
    (H.slow.crossing a (u := 0) (fixed_inside hz))).faint (smaller (hh (G.l a) a 0 hz))
  rw [mul_comm (G.radius a),mul_comm (G.radius a)] at ht
  obtain ⟨b,i,w,hw,he⟩ := H.peak
  have hg := H.error_small (ht.cancel H.slow.radius_ne) i (fixed_inside hw) b
    (smaller (hh b i w hw))
  rw [← he] at hg
  exact unit_of_ne H.max_solid.ne hg

end Maximum
end FlowWord
end Transport
end STLC3
