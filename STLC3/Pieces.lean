/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainTimes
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}


def SlowPiece (p : ℝ → State) (u v τ ξ : ℝ) :=
  ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, ‖p t - p s‖ ≤ τ*‖p s‖ + ξ

/-- Every forward subinterval of an ordinary piece is a genuine
vertex trajectory, including all intermediate states. -/
def FastPiece (X : System m) (i : Label m) (p : ℝ → State) (u v τ : ℝ) :=
  ∀ s ∈ Icc u v, ∀ t ∈ Icc s v, ∃ d ∈ Icc 0 τ, leg X i (p s,d) = p t ∧
    ∀ w ∈ Icc 0 d, ∃ b ∈ Icc s t, p b = leg X i (p s,w)

def Parts (X : System m) (L : Axis) (N : ℕ) (p : ℝ → ℝ → State) (τ ξ : ℝ → ℝ) :=
  ∀ j : ℕ, j < N →
    (∀ᶠ y in 𝓝[>] (0:ℝ), SlowPiece (p y) j (j+1) (τ y) (ξ y)) ∨
    ∃ i, X.speed L i ≠ 0 ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), FastPiece X i (p y) j (j+1) (τ y)

structure Pace (τ ξ G : ℝ → ℝ) : Prop where
  nonneg : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ τ y ∧ 0 ≤ ξ y
  small : Tendsto τ (𝓝[>] 0) (𝓝 0)
  err : Tendsto (fun y => ξ y/y) (𝓝[>] (0:ℝ)) (𝓝 0)
  slow : Tendsto (fun y => τ y*y/G y) (𝓝[>] (0:ℝ)) (𝓝 0)
  high : Tendsto (fun y => ξ y/G y) (𝓝[>] (0:ℝ)) (𝓝 0)

lemma Pace.change (h : Pace τ ξ G)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), ‖q' y - p' y‖ ≤ τ y*‖p' y‖ + ξ y) :
    SlowChange G p' q' := by
  refine ⟨fun y => τ y+ξ y/y,by simpa using h.small.add h.err,?_,?_⟩
  · have ht := h.slow.add h.high
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [add_mul,div_mul_cancel₀ _ (show 0 < y from hy).ne',add_div]
  filter_upwards [he,h.nonneg,self_mem_nhdsWithin] with y hh hn hy
  have hy' : 0 < y := hy
  have hh' := mul_nonneg (div_nonneg hn.2 hy'.le) (norm_nonneg (p' y))
  rw [add_mul,mul_add,mul_add,div_mul_cancel₀ _ hy'.ne']
  linarith only [hh,hh',mul_nonneg hn.1 hy'.le]

lemma SlowPiece.clipped (h : SlowPiece p' s (s+1) t ε) (hu : u ≤ v)
    (ht : 0 ≤ t) (he : 0 ≤ ε) :
    SlowPiece p' (clip u v s) (clip u v (s+1)) t ε := by
  intro x hx y hy
  rcases clip_travel (show s ≤ s+1 from (lt_add_one _).le) hu with hh|hh
  · have hxy : x = y := by
      rw [hh,Icc_self] at hx hy
      exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
    rw [hxy,sub_self,norm_zero]
    exact add_nonneg (mul_nonneg ht (norm_nonneg _)) he
  exact h _ (Icc_subset_Icc hh.1 hh.2 hx) _ (Icc_subset_Icc hh.1 hh.2 hy)

lemma FastPiece.clip_flight (h : FastPiece X i p' s (s+1) t) (hu : u ≤ v) (ht : 0 ≤ t)
    (hh : ∀ w ∈ Icc u v, Seen X P r k n y (p' w))
    (hz : leg X i (p' (clip u v s),0) = p' (clip u v s)) :
    ∃ d ∈ Icc 0 t, Flight X i P r k n y (p' (clip u v s)) (p' (clip u v (s+1))) d := by
  have hm := clip_mono u v (show s ≤ s+1 from (lt_add_one _).le)
  rcases clip_travel (show s ≤ s+1 from (lt_add_one _).le) hu with he|he
  · refine ⟨0,left_mem_Icc.mpr ht,le_rfl,hz.trans (congrArg p' he),?_⟩
    intro b hb
    rw [Icc_self,mem_singleton_iff] at hb
    rw [hb,hz]
    exact hh _ (clip_mem hu _)
  obtain ⟨d,hd,hv,he⟩ := h _ ⟨he.1,hm.trans he.2⟩ _ ⟨hm,he.2⟩
  refine ⟨d,hd,hd.1,hv,?_⟩
  intro w hw
  obtain ⟨b,hb,hb'⟩ := he w hw
  rw [← hb']
  exact hh _ (Icc_subset_Icc (clip_mem hu _).1 (clip_mem hu _).2 hb)


end Cut
end System
end STLC3
