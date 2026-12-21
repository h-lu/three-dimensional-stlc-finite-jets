/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpotEstimates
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
variable (C : Lens V)
def U (i : Label m) := C.u i 0
def side (i : Label m) (k : ℕ) := Taylor.term (fun x => C.f i (x,0)) k

lemma U_ne (hi : F.P (X.vertex i 0) ≠ 0) : C.U i ≠ 0 := by
  have he := V.box.speed ⟨i,hi⟩
  simp only [Box.field,map_zero,Box.first_axis] at he
  rw [U,u,C.raised_zero,C.reflect_zero]
  exact mul_ne_zero C.ε_ne he

lemma side_lead (hr : AxisChoice.Ready F X) (ho : V.order i = some k) :
    C.side i k ≠ 0 ∧ Leading k (fun x => C.f i (x,0)) (C.side i k) := by
  obtain ⟨_,_,ha,hb,_⟩ := C.axis_order hr ho
  rw [side,leading_term hb]
  exact ⟨ha,hb⟩

end Lens

namespace Spot
variable {S D : Spot}

def size (S : Spot) (V : View H) (i : Label m) := AxisChoice.size (V.order i) S.x

namespace Basic
variable (h : S.Basic) (C : Lens V)
include h

lemma radix (hi : F.P (X.vertex i 0) ≠ 0) : S.vx (C.vector i) ∼ₐ scalar tiny (C.U i) :=
  (h.value (C.u_an i)).trans (scalar_lower (C.U_ne hi))

lemma vx_bound (i : Label m) : S.vx (C.vector i) ≲ₐ 1 := h.majorant (C.u_an _)
lemma vx_slow (hi : X.vertex i 0 = 0) : S.vx (C.vector i) ≲ₐ S.x :=
  h.zero (C.u_an _) (C.still hi).1

variable (hr : AxisChoice.Ready F X)
include hr

lemma axis_bounds (i : Label m) :
    S.vy (C.vector i) ≲ₐ |S.size V i|+(|S.y|+|S.z|) ∧
    S.vz (C.vector i) ≲ₐ |S.size V i|+(|S.y|+|S.z|) := by
  have hp : Tendsto (fun s => (S.q s).1) (tiny : Filter ℝ) (𝓝 0) :=
    (continuous_fst.tendsto _).comp h.tends
  have hb : along tiny (fun s => C.f i ((S.q s).1,0)) ≲ₐ S.size V i ∧
      along tiny (fun s => C.g i ((S.q s).1,0)) ≲ₐ S.size V i := by
    rw [size]
    cases ho : V.order i with
    | none =>
      have ht := hp.eventually (C.axis_zero hr ho)
      exact ⟨by rw [along_eq.mpr (ht.mono fun _ hu => hu.1)]; exact no_size _,
        by rw [along_eq.mpr (ht.mono fun _ hu => hu.2)]; exact no_size _⟩
    | some k =>
      obtain ⟨a,b,_,hf,hg⟩ := C.axis_order hr ho
      exact ⟨eval_size hf hp,eval_size hg hp⟩
  have hh := last (abs_nonneg (S.size V i)) (add_nonneg (abs_nonneg S.y) (abs_nonneg S.z))
  have hs : S.size V i ≲ₐ _ := (Dominated.abs_left.mp
    (first (abs_nonneg (S.size V i)) (add_nonneg (abs_nonneg S.y) (abs_nonneg S.z))))
  exact ⟨add_diff ((h.off (C.f_an i)).trans hh) (hb.1.trans hs),
    add_diff ((h.off (C.g_an i)).trans hh) (hb.2.trans hs)⟩

lemma transverse (ho : V.order i = some k) (hy : S.y ≪ₐ S.x^k) (hz : S.z ≪ₐ S.x^k) :
    S.vy (C.vector i) ∼ₐ scalar tiny (C.side i k) * S.x^k := by
  obtain ⟨ha,hb⟩ := C.side_lead hr ho
  have ht : Tendsto (fun s => (S.q s).1) (tiny : Filter ℝ) (𝓝 0) :=
    (continuous_fst.tendsto _).comp h.tends
  exact ((h.off (C.f_an i)).faint ((hy.sum_small hz).trans
    (scalar_factor ha _).2)).step (eval_equiv hb ha ht).error

end Basic
end Spot
end FastSector

end STLC3
