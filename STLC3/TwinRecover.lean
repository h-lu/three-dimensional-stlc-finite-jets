/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

open Scale
namespace Branch
variable (B : Branch D V k)

lemma unpack_limit (H : Contact D V k c e) (w : Witness D V C Q) :
    Tendsto (fun s => unpack k (D.Y.read (Q s))) (𝓝[>] 0) (𝓝 0) := by
  have ht := w.long.tends
  have h₀ := w.compare (total_analytic D V) H.twin.total_slow
  have he := (H.sum.mono (Nat.lt_succ_self k)).scaled.comp ht
  have hl := he.const_mul (C*2)
  rw [mul_zero] at hl
  refine (ht.mono_right nhdsWithin_le_nhds).prodMk_nhds
    (show Tendsto (fun s => ((D.Y.T (Q s))^k)⁻¹ • (D.Y.A (Q s),D.Y.Z (Q s))) (𝓝[>] 0)
      (𝓝 0) from ?_)
  apply squeeze_zero_norm' _ hl
  filter_upwards [w.side,w.long.positive,h₀] with s hs ht hh
  simp only [Function.comp_apply,smul_eq_mul] at ht hh ⊢
  have ha : total D V (Q s) ≤ 2 * total D V (D.core (D.Y.T (Q s))) := by
    linarith only [(abs_le.mp hh).2]
  have hb := hs.2.1.trans (mul_le_mul_of_nonneg_left ha (zero_le_one.trans w.positive.le))
  rw [norm_smul,Prod.norm_def,Real.norm_of_nonneg (by positivity :
    0 ≤ ((D.Y.T (Q s))^k)⁻¹),Real.norm_eq_abs,Real.norm_eq_abs,mul_left_comm (C*2)]
  rw [← mul_assoc C] at hb
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma recover (H : Contact D V k c e) (w : Witness D V C Q) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), B.decode (D.Y.A (Q s),V.Y.A (Q s),D.Y.Z (Q s)) = Q s := by
  filter_upwards [(unpack_limit H w).eventually B.back,w.limit.eventually D.inv.reverse,
    w.long.positive] with s hs hi hp
  have hx : 0 < (D.Y.read (Q s)).1 := hp
  have he := hs hx
  rw [state,Function.comp_apply,pack_unpack k hx,hi] at he
  exact he

end Branch
end Twin
end MonotoneChart
end STLC3
