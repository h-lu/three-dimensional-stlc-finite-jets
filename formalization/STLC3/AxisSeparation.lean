/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

namespace Box
variable (D : Box U a)
open Tame.Preparation Scale

variable (G : Box U b) {n : ℕ} {β : ℝ} {e : Space}


lemma leading_on_core (hp : AnalyticAt ℝ p 0) (hz : p 0 = 0) (hi : Integral X b p)
    (hf : Leading n (fun s => D.D.across (corner b) (s,0)) c)
    (hg : Leading n (fun s => D.D.climb (corner b) (s,0)) β) :
    Leading (n+1) (p ∘ D.D.core)
      (D.factor b 0 * (c * D.col p (0,1,0) 0 + β * D.col p (0,0,1) 0) / ((n:ℝ)+1)) := by
  have hu := hf.smul (Leading.of_analytic (D.col_an hp (0,1,0)))
  have hv := hg.smul (Leading.of_analytic (D.col_an hp (0,0,1)))
  have hw := (Leading.of_analytic (D.factor_an b)).smul (hu.add hv)
  simp only [smul_eq_mul,Nat.add_zero,zero_add] at hw
  apply Leading.primitive (hp.comp_of_eq D.D.core_analytic D.D.core_zero) (by simp [hz])
  exact hw.congr (EventuallyEq.symm (D.slope hp hi))

lemma zero_on_core (hp : AnalyticAt ℝ p 0) (hz : p 0 = 0) (hi : Integral X b p)
    (hf : AxisChoice.Order D.D (corner b) none) :
    ∀ᶠ s in 𝓝 (0:ℝ), p (D.D.core s) = 0 := by
  apply Leading.primitive_zero (hp.comp_of_eq D.D.core_analytic D.D.core_zero) (by simp [hz])
  change ∀ᶠ s in 𝓝 0, D.D.pair (corner b) (s,0) = 0 at hf
  filter_upwards [D.slope hp hi,hf] with s he hs
  rw [he,show D.D.across (corner b) (s,0) = 0 from congrArg Prod.fst hs,
    show D.D.climb (corner b) (s,0) = 0 from congrArg Prod.snd hs]
  ring

lemma separation (ho : AxisChoice.Order D.D (corner b) (some n)) :
    ∃ c β : ℝ, c ≠ 0 ∧ Leading (n+1) (G.D.Y.A ∘ D.D.core) c ∧
      Leading (n+1) (G.D.Y.Z ∘ D.D.core) β := by
  obtain ⟨c,β,hc,hf,hg⟩ := ho
  have ha := D.leading_on_core G.D.Y.axis G.D.Y.base.2.1 G.D.axis hf hg
  have hz := D.leading_on_core G.D.Y.height G.D.Y.base.2.2 G.D.level hf hg
  refine ⟨_,_,?_,ha,hz⟩
  rw [D.col_y,D.col_z,G.transverse,G.second.flat,mul_zero,add_zero,mul_one]
  exact div_ne_zero (mul_ne_zero (D.factor_ne _) hc) (by positivity)

end Box
end FastSector
end STLC3
