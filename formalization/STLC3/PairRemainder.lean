/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProbeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


lemma Shape.slope_limit (D : Shape f) : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) := by
  intro s hs
  exact small_powers (P := fun r => deriv f r ∈ s) D.pos (D.deriv_limit hs)

lemma residue_limit (F : Frame) (a : ℝ) (hf : Puiseux f) (hd : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0))
    (hv : AnalyticAt ℝ V 0) :
    Tendsto (residue F a f V) (𝓝[>] 0) (𝓝 (F.Z (V 0))) := by
  have h := hv.continuousAt.tendsto.comp (graph_limit F a hf)
  simpa only [zero_mul,sub_zero] using! ((F.Z.continuous.tendsto _).comp h).sub
    (hd.mul (((Y F).continuous.tendsto _).comp h))

lemma coefficient (F : Frame) (a : ℝ) (hf : Puiseux f) (hd : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0))
    (hv : AnalyticAt ℝ V 0) (k : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 2+r^(k+3)*sensitivity F a f V r ∈ Icc (1:ℝ) 3 := by
  have h := residue_limit F a hf hd (analytic_eval hv.fderiv (analyticAt_const (v := F.vertical 1)))
  have he : Tendsto (fun r => 2+r^(k+3)*sensitivity F a f V r) (𝓝[>] (0:ℝ)) (𝓝 2) := by
    simpa using! (((powers (Nat.succ_pos (k+2))).mono_right nhdsWithin_le_nhds).mul h).const_add 2
  exact he.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

lemma joined_regular (hi : X.speed L i ≠ 0) (hj : X.speed L j ≠ 0) :
    AnalyticAt ℝ (joined X L i j) 0 :=
  (unit_analytic (X.velocity_analytic _) hi).add (unit_analytic (X.velocity_analytic _) hj).neg

lemma joined_tangent (hi : X.speed L i ≠ 0) (hj : X.speed L j ≠ 0) :
    ∀ᶠ q in 𝓝 0, L (joined X L i j q) = 0 := by
  filter_upwards [unit_hit (X.velocity_analytic _) hi,unit_hit (X.velocity_analytic _) hj]
    with q hv hw
  change L (unit L (X.vertex i) q + -unit L (X.vertex j) q) = 0
  change L (unit L (X.vertex i) q) = 1 at hv
  change L (unit L (X.vertex j) q) = 1 at hw
  rw [map_add,map_neg,hv,hw,add_neg_cancel]

lemma bracket_regular (hi : X.speed L i ≠ 0) (hj : X.speed L j ≠ 0) :
    AnalyticAt ℝ (bracket X L i j) 0 :=
  lie_analytic (unit_analytic (X.velocity_analytic _) hi)
    (unit_analytic (X.velocity_analytic _) hj).neg

lemma pair_algebra {R B C : ℝ} {k : ℕ} (hr : r ∈ Ioo (0:ℝ) (1/5))
    (hc : C ∈ Icc (1:ℝ) 3)
    (hp : 0 < R*C + r^(k+3)*(B+r^k))
    (hn : 0 < R*C + r^(k+3)*(-B+r^k)) (hs : R ≤ r^(2*k+3)) :
    |R| ≤ r^k ∧ |B| ≤ 4*r^k := by
  have hh : r^(2*k+3) = r^(k+3)*r^k := by ring
  rw [hh] at hs
  have hv := pow_pos hr.1 (k+3)
  have ht := pow_pos hr.1 k
  have hl := pow_le_one₀ hr.1.le (by linarith only [hr.2]) (n := k+3)
  have hu : R*C ≤ 3*(r^(k+3)*r^k) := by
    have h := mul_le_mul hs hc.2 (zero_le_one.trans hc.1) (mul_pos hv ht).le
    linarith only [h]
  constructor
  · rw [abs_le]
    constructor
    · by_contra! h
      linarith only [hp,hn,h,mul_le_mul_of_nonpos_left hc.1 (h.trans (neg_lt_zero.mpr ht)).le,
        mul_le_mul_of_nonneg_right hl ht.le]
    exact hs.trans (mul_le_of_le_one_left ht.le hl)
  rw [abs_le]
  exact ⟨le_of_mul_le_mul_left (by linarith only [hp,hu]) hv,
    le_of_mul_le_mul_left (by linarith only [hn,hu]) hv⟩


end Cut
end System
end STLC3
