/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j}
open Tame.Preparation Scale
variable {g r : ℝ × ℝ → ℝ} {t : ℝ → ℝ}

open MonotoneChart FastSector
variable {U₀ : Direction F X} {d : FastLabel F X} (G : FastSector.Box U₀ d)

variable {u : ℝ → ℝ}

open Visit


def baseCharge (f : Family B D F i X univ K) := Scale.along tiny f.price
def slotCharge (f : Family B D F i X univ K) (j : Fin n) :=
  Scale.along tiny (fun s => f.toll s j)

lemma slotCharge_pos (f : Family B D F i X univ K) (j : Fin n) : 0 < f.slotCharge j :=
  along_pos.mpr ((f.toll_pos.filter_mono tiny_le).mono fun _ h => h.1 _)

lemma baseCharge_pos (h : f.Realizes P Q b c) : 0 < f.baseCharge :=
  along_pos.mpr ((h.small.filter_mono tiny_le).mono fun _ h => h.1)

lemma baseCharge_le (h : f.Realizes P Q b c) (j : Fin n) : f.baseCharge ≲ₐ f.slotCharge j :=
  below (baseCharge_pos h).le (along_le.mpr ((f.toll_lower j h).filter_mono tiny_le))

namespace Visit
variable (w : f.Visit)

lemma early (h : f.Realizes P Q b c) :
    Scale.along tiny w.B₀ ≪ₐ Scale.along tiny (f.price ∘ w.base) := by
  have hp : 0 < Scale.along tiny (f.price ∘ w.base) :=
    along_pos.mpr (((w.right.eventually h.small).filter_mono tiny_le).mono fun _ h => h.1)
  have he := infinitesimal.mpr ((w.gamma_small h).mono_left tiny_le)
  change Scale.along tiny (fun s => w.gamma s / (f.price ∘ w.base) s) ≪ₐ 1 at he
  rw [along_div] at he
  have hg := he.mul_right (Scale.along tiny (f.price ∘ w.base))
  rw [div_mul_cancel₀ _ hp.ne',one_mul] at hg
  refine Dominated.faint ?_ hg
  obtain ⟨C,_,hc⟩ := w.B₀_bounds
  refine Transport.Slot.limited (C := C) ?_
  filter_upwards [hc.filter_mono tiny_le,w.gamma_nonneg.filter_mono tiny_le] with s hs ht
  rw [abs_of_nonneg hs.1,abs_of_nonneg ht]
  exact hs.2.2

def read (p : Space) (s : ℝ) :=
  gradient G.D.I (G.D.Y.read (w.q s)) (w.p s) p

lemma read_analytic (p : Space) : AnalyticAt ℝ (w.read G p) 0 := by
  have ht := G.D.Y.analytic.comp_of_eq w.q_analytic w.q_zero
  have ha := G.D.inv.regular.fderiv.comp_of_eq ht (by simp [w.q_zero])
  change AnalyticAt ℝ (fun s => w.p s (fderiv ℝ G.D.I (G.D.Y.read (w.q s)) p)) 0
  exact analytic_eval w.p_analytic (analytic_eval ha analyticAt_const)

lemma read_size (p : Space) : Scale.along tiny (w.read G p) ≲ₐ 1 := by
  have hh := mag_limit ((w.read_analytic G p).continuousAt.tendsto.comp tiny_limit)
  simpa only [Function.comp_id,mag_real,Dominated.abs_left] using hh

lemma read_up : 1 ≲ₐ Scale.along tiny (w.read G (0,0,1)) := by
  have he : w.read G (0,0,1) 0 = 1 := by
    rw [read,gradient,w.q_zero,G.D.Y.zero,G.D.inv.differential.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,← G.D.up,
      ContinuousLinearEquiv.symm_apply_apply]
    exact w.pz_zero
  have hh := mag_unit ((w.read_analytic G (0,0,1)).continuousAt.tendsto.comp tiny_limit)
    (he.trans_ne one_ne_zero)
  simpa only [Function.comp_id,mag_real,Dominated.abs_right] using hh

end Visit
end Hierarchy.Family
end STLC3
