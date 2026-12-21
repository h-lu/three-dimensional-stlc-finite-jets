/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParallelSupply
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
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}


variable {c e : ℝ}

/-- All initially nonzero pairs except those on opposite rays. -/
def ParallelTest (F : Frame) (X : System m) (b : ℝ) (Q : ℝ → State) :=
  ∃ i j, (F.P (X.vertex i 0) ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ X.vertex j 0 = c • X.vertex i 0) ∧
    Opposed F X i j Q b

def FastTest (F : Frame) (X : System m) (b : ℝ) (Q : ℝ → State) :=
  IndependentTest F X b Q ∨ ParallelTest F X b Q

theorem parallel_pairs (ho : F.Oriented X) (hX : X.drift 0 = 0) (hb : 0 ≤ b) :
    Excludes F X (ParallelTest F X b) := by
  let A := fun i j => F.P (X.vertex i 0) ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ X.vertex j 0 = c • X.vertex i 0
  let P := fun i j Q => A i j ∧ Opposed F X i j Q b
  have he (i j) : Excludes F X (P i j) := by
    by_cases h : A i j
    · obtain ⟨hp,c,hc,hr⟩ := h
      exact (parallel_exclusion (ho.fields hX i) hp hc hr hb).mono fun _ hp => hp.2
    exact ⟨System.Supply.zero X,System.Supply.zero X.opposite,
      Eventually.of_forall fun _ _ _ _ hp => (h hp.1).elim⟩
  exact Excludes.some fun i => Excludes.some (he i)

theorem fast_pairs (ho : F.Oriented X) (hX : X.drift 0 = 0) (hb : 0 ≤ b) :
    Excludes F X (FastTest F X b) :=
  (independent_pairs ho hX hb).union (parallel_pairs ho hX hb)

lemma aligned (he : F.Z E = 0) (hw : F.Z W = 0) (hp : F.P E ≠ 0)
    (hd : det (F.P E) (F.P W) = 0) : ∃ c : ℝ, W = c • E := by
  let c := dot (F.P E) (F.P W) / ‖F.P E‖^2
  have h : F.P W - c • F.P E = 0 := by
    have h := lagrange (F.P E) (F.P W - c • F.P E)
    rw [det_sub,det_mul,det_self,hd,mul_zero,sub_zero,Turn.dot_sub,
      show c * ‖F.P E‖^2 = _ from div_mul_cancel₀ _ (by positivity),sub_self,
      zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact norm_eq_zero.mp ((mul_eq_zero.mp (eq_zero_of_pow_eq_zero h)).resolve_left
      (norm_ne_zero_iff.mpr hp))
  refine ⟨c,F.injective (Prod.ext ?_ ?_)⟩
  · change F.P W = F.P (c • E)
    rw [map_smul,sub_eq_zero.mp h]
  change F.Z W = F.Z (c • E)
  rw [hw,map_smul,he,smul_zero]

lemma flat_zero (hz : F.Z E = 0) (hp : F.P E = 0) : E = 0 := by
  apply F.injective
  rw [map_zero]
  exact Prod.ext hp hz

lemma Opposed.antiparallel (h : Opposed F X i j Q b)
    (hf : F.Z (X.vertex i 0) = 0) (hg : F.Z (X.vertex j 0) = 0)
    (hp : F.P (X.vertex i 0) ≠ 0) (hr : F.P (X.vertex j 0) ≠ 0)
    (hx : ¬FastTest F X b Q) :
    ∃ c : ℝ, 0 < c ∧ X.vertex j 0 = -c • X.vertex i 0 := by
  have hd : det (F.P (X.vertex i 0)) (F.P (X.vertex j 0)) = 0 := by
    by_contra he
    exact hx (.inl ⟨i,j,he,h⟩)
  obtain ⟨c,hc⟩ := aligned hf hg hp hd
  rcases lt_trichotomy c 0 with hn|hn|hn
  · exact ⟨-c,neg_pos.mpr hn,by rw [neg_neg,hc]⟩
  · exact (hr (by rw [hc,hn,zero_smul,map_zero])).elim
  exact (hx (.inr ⟨i,j,⟨hp,c,hn,hc⟩,h⟩)).elim

end MonotoneChart
end STLC3
