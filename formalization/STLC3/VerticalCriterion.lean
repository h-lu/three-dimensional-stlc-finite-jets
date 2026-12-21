/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReturnColumn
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

open PlaneWeight Visit Sheet 
variable {w : PlaneWeight} {L : ℕ} {M : Value tiny} {y : Fin n}


lemma read_write_derivative (C : Lens V) : ∀ᶠ q in 𝓝 (0:State), ∀ v : Space,
    fderiv ℝ C.read q (fderiv ℝ C.write (C.read q) v) = v := by
  filter_upwards [C.return_state,C.read_limit.eventually C.write_an.eventually_analyticAt,
    C.read_an.eventually_analyticAt,C.read_limit.eventually C.return_space.eventually_nhds]
    with q he hh ha hs v
  have hd : HasFDerivAt C.read (fderiv ℝ C.read q) (C.write (C.read q)) := by
    rw [he]; exact ha.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun ((hd.comp _ hh.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hs)) v

lemma vertical_criterion (f : Family B D F i X univ K) (j : Fin n) (C : Lens V) :
    ∀ᶠ s in tiny, ∀ v : State, ∀ c : ℝ, f.covector s v = -c →
    (f.localize j C s v + c • f.localize j C s F.ez).1 = 0 →
    (f.localize j C s v + c • f.localize j C s F.ez).2.1 = 0 → F.P v = 0 := by
  let q := (after f j).q
  have ht := Record.after_limit f j
  have hp := (ScaledPair.limit_eval ((after f j).p_analytic.continuousAt.tendsto.comp tiny_limit)
    (C.normal_an.continuousAt.tendsto.comp ht))
  have h₀ : (after f j).p 0 (C.normal 0) ≠ 0 := by
    rw [C.normal_zero]; exact (after f j).pz_zero.trans_ne one_ne_zero
  filter_upwards [ht.eventually C.write_read,f.finalD_unit j,
    (f.suffix_covector j).filter_mono tiny_le,hp.eventually_ne h₀] with s hh hi hd hz v c he hx hy
  let u := v + c • F.ez
  let r := Ring.inverse (f.finalD j s) u
  let a := fderiv ℝ C.read (q s) r
  have hu : f.finalD j s r = u := by
    rw [show r = _ from (rfl : r = Ring.inverse (f.finalD j s) u),
      ← mul_apply_eq_comp,Ring.mul_inverse_cancel _ hi,one_apply_eq_self]
  have ha : a = a.2.2 • eZ := by
    have hb : a = f.localize j C s v + c • f.localize j C s F.ez := by
      rw [← map_smul,← map_add]; rfl
    have h₁ : a.1 = 0 := hb ▸ hx
    have h₂ : a.2.1 = 0 := hb ▸ hy
    ext <;> simp [eZ,h₁,h₂]
  have hr : r = a.2.2 • C.normal (q s) := by
    have hb : fderiv ℝ C.write (C.read (q s)) a = r := hh r
    rw [ha,map_smul] at hb
    exact hb.symm
  have hp : (after f j).p s r = 0 := by
    rw [← hd]
    change f.covector s (f.finalD j s r) = 0
    rw [hu]
    simp [u,he,show f.covector s F.ez = 1 by simp [covector,Frame.normal,Frame.ez]]
  rw [hr,map_smul,smul_eq_mul] at hp
  have hz' := (mul_eq_zero.mp hp).resolve_right hz
  rw [hr,hz',zero_smul,map_zero] at hu
  simpa [u,Frame.ez] using (congrArg F.P hu.symm)
end Hierarchy.Family

end STLC3
