/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowSense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart

def wind (ν : ℝ) (q y : Space) := q.1*y.2.1 - ν*q.2.1*y.1

end FastSector

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight
variable {m : ℕ} {X₀ : System m} {H₀ : Fan F X₀} {V : View H₀} {C : Lens V}
    {i : Label m} {s : ℝ}
open Tame.OnStrip

namespace Normalized
variable (h : A.Normalized F w t L) (D₀ : C.Model w t L i)
include h

lemma rotation_eq (hr : r ∈ Icc (0:ℝ) 1) (ha : AnalyticAt ℝ A.q (0,r)) :
    ∀ᶠ s in tiny,
      (s^(V.δ w i) * A.spin F (C.field i) r s)/s^(w.x+w.y) =
      rate (A.X F) r s / s^w.x * (D₀.field (s,A.pos F w t L (s,r))).2.1 -
      rate (A.Y F) r s / s^w.y * (D₀.field (s,A.pos F w t L (s,r))).1 := by
  filter_upwards [tiny_pos,(fixed_limit r).eventually ha.eventually_analyticAt,
    (fixed_limit r).eventually (h.chart hr),(h.along_pos hr).eventually (D₀.equation (h.hz _ hr))]
    with s hs hh he hm
  change w.D 0 L s (D₀.field (s,A.pos F w t L (s,r))) = _ at hm
  rw [D_full,he] at hm
  have hx := congrArg Prod.fst hm
  have hy := congrArg (fun z : Space => z.2.1) hm
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hx hy
  rw [spin_eq hh _ (Y := C.vector i) rfl,mul_sub,mul_left_comm _ (rate (A.X F) r s),
    mul_left_comm _ (rate (A.Y F) r s),← hx,← hy,pow_add]
  field_simp

lemma rotation_limit (hr : r ∈ Icc (0:ℝ) 1) (ha : AnalyticAt ℝ A.q (0,r)) :
    Tendsto (fun s => (s^(V.δ w i) * A.spin F (C.field i) r s)/s^(w.x+w.y))
      (tiny : Filter ℝ) (𝓝 (w.x * wind (w.ratio w.y) (A.pos F w t L (0,r))
        (D₀.limit (A.pos F w t L (0,r))))) := by
  have hx := (h.x.lead hr).euler w.positive
  have hy := (h.y.lead hr).euler w.ypos
  have ht := h.along_field D₀ hr
  have h₁ := continuousAt_snd.tendsto.comp ht
  have h₂ := continuousAt_fst.tendsto.comp h₁
  have h₃ := continuousAt_fst.tendsto.comp ht
  have he := ((hx.scaled.mono_left tiny_le).mul h₂).sub ((hy.scaled.mono_left tiny_le).mul h₃)
  have hn : (w.x:ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  have hval (u v : Space) : w.x * wind (w.ratio w.y) u v =
      w.x*u.1*v.2.1 - w.y*u.2.1*v.1 := by
    unfold wind ratio
    field_simp
  rw [hval]
  simp only [smul_eq_mul,← div_eq_inv_mul] at he
  exact he.congr' ((h.rotation_eq D₀ hr ha).mono fun _ he => he.symm)

end Normalized
end Transport.Sheet

end STLC3
