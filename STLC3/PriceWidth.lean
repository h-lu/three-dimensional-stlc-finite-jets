/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OffsetPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Visit 
variable {w : f.Visit}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

omit A in
lemma price_height (w : f.Visit) : along tiny w.B₀ ≲ₐ along tiny w.height := by
  have he : along tiny w.B₀ = along tiny (radial w.height)*along tiny w.pz := by
    rw [← along_mul,along_eq]
    filter_upwards [w.height_radial.filter_mono (tiny_le.trans nhdsWithin_le_nhds),
      (w.pz_limit.eventually_const_lt one_pos).filter_mono tiny_le] with s hs hp
    rw [hs,div_mul_cancel₀ _ hp.ne']
  have hp := mag_limit (w.pz_limit.mono_left tiny_le)
  rw [mag_real,Dominated.abs_left] at hp
  rw [he]
  exact (real_radial w.height_analytic).mul_bound hp

lemma fast_prefix {a : FastLabel F X} {U : Direction F X} (G : FastSector.Box U a)
    (hn : w.Negative (X.vertex a)) :
    along tiny w.B₀ ≲ₐ along tiny (G.D.Y.A ∘ w.q) := by
  obtain ⟨O⟩ := A.offset hn G.D.initial_ne
  have hh := (A.lift_distance O).trans (mag_scale O.leading)
  refine ((price_height w).trans hh).trans ?_
  obtain ⟨c,hc⟩ := (grain_order (k := O.d) w.height_analytic).mp
    (by rw [mag_real,Dominated.abs_left]; exact hh)
  have hv : Leading 0 (fun _ => F.point 0 1) (F.point 0 1) :=
    ⟨fun _ => F.point 0 1,analyticAt_const,rfl,by simp⟩
  have hd : Leading O.d (fun s => w.raised s - w.q s) (c • F.point 0 1) := by
    simpa only [Nat.add_zero,Visit.raised,add_sub_cancel_left] using hc.smul hv
  have he := Leading.difference hd G.D.Y.axis w.raised_analytic w.q_analytic
    w.raised_zero w.q_zero
  have hu : fderiv ℝ G.D.Y.A 0 (F.point 0 1) = 0 :=
    congrArg (fun p : Space => p.2.1) ((G.D.matrix _).symm.trans G.D.up)
  rw [map_smul,hu,smul_zero] at he
  have hy : Leading O.d (G.D.Y.A ∘ w.q) (fderiv ℝ G.D.Y.A 0 O.u) := by
    simpa only [Function.comp_def,sub_zero,sub_sub_cancel] using
      (O.eval G.D.Y.axis G.D.Y.base.2.1 G.D.axis).sub he
  rw [← Dominated.abs_right,← mag_real]
  exact mag_lower hy (G.D.transverse_ne _ (O.area_ne G.D.initial_ne))

lemma prefix_slot {a : FastLabel F X} {U : Direction F X} (G : FastSector.Box U a)
    (hj : f.Live j) (hi : i j = a.val) (hu : f.OnSlot j u) :
    along tiny (after f j).B₀ ≲ₐ along tiny (G.D.Y.A ∘ f.sampleAt j u) := by
  rw [hu.eq (OnSlot.duration f j) (p := G.D.Y.A) (by rw [hi]; exact G.D.axis)]
  exact A.fast_prefix G (hi ▸ (after f j).slot_negative A.actual after_slot hj)

end Scene
end Hierarchy.Family

end STLC3
