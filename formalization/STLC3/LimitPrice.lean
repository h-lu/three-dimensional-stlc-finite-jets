/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LimitMotion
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

lemma ratio_vanish {f : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (h : Tendsto (fun s => f s/s^k) (tiny : Filter ℝ) (𝓝 c)) :
    c = 0 ↔ along tiny f ≪ₐ grain^k := by
  have hn := pow_ne_zero k grain_pos.ne'
  have he : along tiny (fun s => f s/s^k) = along tiny f/grain^k := by
    rw [along_div,← show grain^k = along tiny (fun s => s^k) from (along_pow tiny id k).symm]
  constructor
  · rintro rfl
    have hh := infinitesimal.mpr h
    rw [he] at hh
    simpa only [one_mul] using hh.from_ratio hn
  intro hh
  exact tendsto_nhds_unique h (infinitesimal.mp (by rw [he]; exact hh.ratio_small hn))

end Scale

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

lemma pay_limit (hr : r ∈ Icc (0:ℝ) 1) (T : ℝ) :
    Tendsto (fun s => (s^(V.δ w i) * A.payment (C.field i) (s,r))/s^L)
      (tiny : Filter ℝ) (𝓝 ((A.piece F w t L T).pay D₀.limit r)) := by
  apply (tendsto_dot (h.along_cov hr) (h.along_field D₀ hr)).congr'
  filter_upwards [(fixed_limit r).eventually (h.payment D₀ hr),tiny_pos] with s he hs
  exact (eq_div_iff (pow_ne_zero _ hs.ne')).mpr ((mul_comm ..).trans he)

lemma pay_iff (hr : r ∈ Icc (0:ℝ) 1) (T : ℝ) :
    (A.piece F w t L T).pay D₀.limit r = 0 ↔
      V.factor w i * along tiny (fun s => A.payment (C.field i) (s,r)) ≪ₐ grain^L := by
  rw [ratio_vanish (h.pay_limit D₀ hr T),along_mul]
  rfl

end Normalized
end Transport.Sheet

end STLC3
