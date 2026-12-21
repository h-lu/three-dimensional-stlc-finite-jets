/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastAnchor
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

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

namespace Anchor
variable (U : Anchor F X i (X.vertex j 0)) (V : Anchor F X j (X.vertex i 0))

theorem ordered (hc : 1 < C) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) Q N, Adverse F X i j Q N →
      Dial (U.T ∘ Q) → Dial (V.T ∘ Q) →
      (∀ᶠ s in 𝓝[>] (0:ℝ), V.T (Q s) ≤ U.T (Q s) ∧
        |U.Z (Q s)| ≤ C*U.T (Q s)) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ P.sets τ, 0 < F.gain a x (Q s) := by
  obtain ⟨B,he⟩ := U.box V
  obtain ⟨P,hp⟩ := B.advantages hc
  rw [he] at hp
  refine ⟨P,?_⟩
  filter_upwards [hp] with τ hh a Q N h ht ha hs
  apply hh a Q N h ht ha
  filter_upwards [hs,ht.positive] with s he h₀
  exact ⟨he.1.trans (le_mul_of_one_le_left h₀.le one_le_two),he.2⟩

def Bounded (Q : ℝ → State) (C : ℝ) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), |U.Z (Q s)| ≤ C*max (U.T (Q s)) (V.T (Q s))

/-- Independent fast directions. Both coordinate orders and the supply
are fixed before the analytic test arc. Gain is tested back in F. -/
theorem independent (hc : 1 < C) :
    ∃ P : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) Q N, Adverse F X i j Q N →
      Dial (U.T ∘ Q) → Dial (V.T ∘ Q) → U.Bounded V Q C → V.Bounded U Q C →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ P.sets τ, 0 < F.gain a x (Q s) := by
  obtain ⟨P,hp⟩ := U.ordered V hc
  obtain ⟨R,hr⟩ := V.ordered U hc
  refine ⟨P.union R,?_⟩
  filter_upwards [hp,hr] with τ hp hr a Q N h ht ha hu hv
  rcases one.dichotomy (from_analytic ha.analytic).known
    (from_analytic ht.analytic).known with he|he
  · have hb := hp a Q N h ht ha (by
      filter_upwards [he,hu] with s hs h
      simp only [Function.comp_apply] at hs
      exact ⟨hs,by rwa [max_eq_left hs] at h⟩)
    filter_upwards [hb] with s hs
    obtain ⟨x,hx,hg⟩ := hs
    exact ⟨x,Or.inl hx,hg⟩
  have hb := hr a Q N h.swap ha ht (by
    filter_upwards [he,hv] with s hs h
    simp only [Function.comp_apply] at hs
    exact ⟨hs.le,by rwa [max_eq_left hs.le] at h⟩)
  filter_upwards [hb] with s hs
  obtain ⟨x,hx,hg⟩ := hs
  exact ⟨x,Or.inr hx,hg⟩

end Anchor

lemma Adverse.reverse (h : Adverse F X i j Q N) :
    Adverse F.flip X.opposite i j Q (-N) := by
  have hm : F.flip.point 0 1 = -F.point 0 1 := by
    rw [Frame.flip_point,Frame.point,Frame.point,← map_neg,Prod.neg_mk,neg_zero]
  refine ⟨h.arc,h.zero,h.normal.neg,by simp only [Pi.neg_apply,neg_apply,hm,map_neg,neg_neg,h.unit],?_⟩
  filter_upwards [h.negative] with s hs
  simpa only [Pi.neg_apply,neg_apply,System.opposite_vertex,map_neg,neg_neg,neg_eq_zero] using hs

end MonotoneChart
end STLC3
