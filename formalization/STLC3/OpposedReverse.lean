/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinSource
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

def Offset.reverse (O : Offset F X i Q b) : Offset F.flip X.opposite i Q b where
  arc := O.arc
  start := O.start
  τ := -O.τ
  regular := O.regular.neg
  zero := neg_eq_zero.mpr O.zero
  d := O.d
  pos := O.pos
  u := O.u
  leading := by
    have ht : Tendsto (fun s => (-O.τ s,(0:State))) (𝓝 0) (𝓝 0) := by
      have hh := O.regular.continuousAt.tendsto
      rw [O.zero] at hh
      simpa using! hh.neg.prodMk_nhds (tendsto_const_nhds (x := (0:State)))
    apply O.leading.congr
    filter_upwards [ht.eventually (X.opposite_evolve (corner_cube i))] with s hs
    simp only [offset,Turn.axis,Pi.neg_apply,hs,neg_neg]
  plane := O.plane
  ortho := by
    rw [Frame.flip_P,Frame.flip_P,System.opposite_vertex,map_neg]
    have h := O.ortho
    simp only [dot,PiLp.neg_apply] at h ⊢
    linarith
  height := by simpa only [Frame.flip_Z,abs_neg,Frame.flip_P] using O.height

lemma Opposed.reverse (h : Opposed F X i j Q b) : Opposed F.flip X.opposite i j Q b := by
  obtain ⟨N,hn⟩ := h.adverse
  refine ⟨⟨_,hn.reverse⟩,h.left.map Offset.reverse,h.right.map Offset.reverse,?_⟩
  filter_upwards [h.cross] with s hh
  simp only [area,Frame.flip_P,System.opposite_vertex,map_neg,det,PiLp.neg_apply] at hh ⊢
  linarith only [hh]

lemma apart_exists (he : F.P E ≠ 0) : ∃ W, Apart F E W := by
  by_cases h : F.P E 0 = 0
  · have hh : F.P E 1 ≠ 0 := by
      intro hz
      apply he
      rw [basis_decomp (F.P E),h,hz,zero_smul,zero_smul,zero_add]
    exact ⟨F.point (basis 0) 0,by simp [Apart,area,det,basis,hh]⟩
  exact ⟨F.point (basis 1) 0,by simp [Apart,area,det,basis,h]⟩

lemma area_parallel (F : Frame) (E W : State) (c : ℝ) :
    area F (-W) (c • E) = c * -area F W E := by
  rw [area,area,map_smul,map_neg,det_mul]
  simp only [det,PiLp.neg_apply]
  ring

lemma dual_parallel (F : Frame) (E W : State) (hc : 0 < c) :
    dual F (c • E) (-W) = -dual F E W := by
  apply ContinuousLinearMap.ext
  intro p
  rw [dual_eq,neg_apply,dual_eq,area_parallel,area,map_smul,det_mul,
    mul_div_mul_left _ _ hc.ne',div_neg_eq_neg_div]
  rfl

end MonotoneChart
end STLC3
