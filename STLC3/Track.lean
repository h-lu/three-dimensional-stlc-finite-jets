/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotChange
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

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


/-- A subdivided path before choosing the two visits. The orientation
flag records a net decrease when true and an increase when false. -/
structure Track (X : System m) (F : Frame) (a : ℝ) (rev : Bool) (N D : ℕ)
    (p : ℝ → ℝ → State) (τ ξ G : ℝ → ℝ) : Prop where
  known : KnownCurve p
  small : Confined N p
  parts : Parts X (T F a) N p τ ξ
  pace : Pace τ ξ G
  size : ∃ C, ∀ᶠ r in 𝓝[>] (0:ℝ), VisitBound F a C r N (p r)
  gain : one.known G
  span : ∀ᶠ r in 𝓝[>] (0:ℝ), r^D ≤ G r ∧ ContinuousOn (p r) (Icc (0:ℝ) N) ∧
    (∀ s ∈ Icc (0:ℝ) N, F.P (p r s) ≠ 0) ∧ Visit F a (p r 0) ∧ Visit F a (p r N) ∧
    G r ≤ capped F r rev (p r N) - capped F r rev (p r 0)

def SelectedArc (F : Frame) (a : ℝ) (rev : Bool) (N : ℕ) (p : ℝ → ℝ → State)
    (G u v : ℝ → ℝ) :=
  one.known u ∧ one.known v ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    Boundaries N (u r) (v r) ∧ Excursion F a (p r) (u r) (v r) ∧
    Y F (p r (headAt rev (u r) (v r))) < r ∧
    c*G r < Y F (p r (tailAt rev (u r) (v r))) - Y F (p r (headAt rev (u r) (v r)))


namespace Track
variable (h : Track X F a rev N D p₀ τ ξ G)
include h

lemma pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < G r :=
  (h.span.and eventually_mem_nhdsWithin).mono fun _ he => (pow_pos he.2 _).trans_le he.1.1

lemma tolerance (C : ℝ) (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ‖Y F‖*(τ r*(C*r)+ξ r) ≤ c*G r := by
  have ht := ((h.pace.slow.const_mul C).add h.pace.high).const_mul ‖Y F‖
  rw [mul_zero,zero_add,mul_zero] at ht
  filter_upwards [ht.eventually_le_const hc,h.pos] with r hh hr
  rw [← div_le_iff₀ hr]
  convert hh using 1
  ring

theorem window : ∃ u v, SelectedArc F a rev N p₀ G u v := by
  obtain ⟨C,hC⟩ := h.size
  let c : ℝ := 1/(2*N+1)
  have hc : 0 < c := by unfold c; positivity
  have hh : 2*N*c < 1 := by
    unfold c
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    linarith
  have hn : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ τ r ∧ 0 ≤ c*G r :=
    (h.pace.nonneg.and h.pos).mono fun _ h => ⟨h.1.1,(mul_pos hc h.2).le⟩
  have hs := h.parts.slot_change h.small h.pace.small hn hC (h.tolerance C hc) rev
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ u v, Advances F a (p₀ r) N rev r (c*G r) u v := by
    filter_upwards [hs,h.span,h.pos,hn] with r hs ha hr hn
    obtain ⟨_,ht,hb,hu,hv,hg⟩ := ha
    exact advances_of_slots ht hb hu hv hn.2 hs (lt_of_lt_of_le (by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hr hh) hg)
  obtain ⟨u,v,hu,hv,he⟩ := select_advance h.known (one.mul (one.const c) h.gain) he.frequently
  refine ⟨u,v,hu,hv,c,hc,?_⟩
  filter_upwards [he,h.span] with r he hh
  exact ⟨he.1,he.excursion hh.2.1 hh.2.2.1,he.2.2.2.2.2⟩

end Track

end Cut
end System
end STLC3
