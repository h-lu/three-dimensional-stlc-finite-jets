/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentShift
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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

variable {e₀ : ℕ}

lemma Slices.append (h : Slices U V' Z μ B t N p') (h' : Slices U V' Z μ B t M q')
    (he : p' N = q' 0) : Slices U V' Z μ B t (N+M) (splice N p' q') := by
  intro j hj u hu v hv
  by_cases hl : j < N
  · have hh : (j:ℝ)+1 ≤ N := by exact_mod_cast hl
    rw [show splice N p' q' u = p' u from ite_eq_left (hu.2.trans hh),
      show splice N p' q' v = p' v from ite_eq_left (hv.2.trans hh)]
    exact h _ hl _ hu _ hv
  have h₁ : N ≤ j := le_of_not_gt hl
  have h₂ : (N:ℝ) ≤ j := by exact_mod_cast h₁
  have hd := (Nat.cast_sub (R := ℝ) h₁).symm
  rw [splice_right he (h₂.trans hu.1),splice_right he (h₂.trans (hu.1.trans hv.1))]
  exact h' (j-N) (by omega) _ (shift_mem hd hu) _ (shift_mem' hd hv)

lemma Itinerary.enlarge (h : Itinerary X L Z μ U V' B N p₀ τ)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), τ y ≤ σ y) : Itinerary X L Z μ U V' B N p₀ σ := by
  obtain ⟨C,hc,ht⟩ := h.types
  exact ⟨h.known,h.small,h.cont,h.slices,C,hc,fun j hj => (ht j hj).enlarge
    (he.mono fun _ hh => mul_le_mul_of_nonneg_left hh hc.le)⟩

lemma Itinerary.append (h : Itinerary X L Z μ U V' B N p₀ τ)
    (h' : Itinerary X L Z μ U V' B M q₀ τ)
    (hn : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ τ y)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), p₀ y N = q₀ y 0) :
    Itinerary X L Z μ U V' B (N+M) (concatenate N p₀ q₀) τ := by
  refine ⟨h.known.branch (h'.known.shift (one.const N)) (one.const N),
    h.small.concatenate h'.small,?_,?_,?_⟩
  · filter_upwards [h.cont,h'.cont,he] with r hp hq he
    rw [Nat.cast_add]
    exact splice_cont hp hq he (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [h.slices,h'.slices] with t hp hq
    filter_upwards [hp,hq,he] with r hp hq he
    exact hp.append hq he
  obtain ⟨C,hC,hp⟩ := h.types
  obtain ⟨D,hD,hq⟩ := h'.types
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  intro j hj
  by_cases hl : j < N
  · apply (hp j hl).shift (sub_zero _) _ (hn.mono fun _ h =>
      mul_le_mul_of_nonneg_right (le_max_left C D) h)
    have hu : (j:ℝ)+1 ≤ N := by exact_mod_cast hl
    exact Eventually.of_forall fun _ _ hs => by rw [sub_zero]; exact ite_eq_left (hs.2.trans hu)
  have h₁ : N ≤ j := le_of_not_gt hl
  have h₂ : (N:ℝ) ≤ j := by exact_mod_cast h₁
  apply (hq (j-N) (by omega)).shift (Nat.cast_sub (R := ℝ) h₁).symm _
    (hn.mono fun _ h => mul_le_mul_of_nonneg_right (le_max_right C D) h)
  exact he.mono fun _ h _ hs => splice_right h (h₂.trans hs.1)

def Connect (X : System m) (L Z : Axis) (μ : ℝ) (U V : Move) (B : Pack E)
    (N : ℕ) (τ : ℝ → ℝ) (x y : ℝ → State) :=
  ∃ p, Itinerary X L Z μ U V B N p τ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), p r 0 = x r ∧ p r N = y r

lemma Connect.append (h : Connect X L Z μ U V' B N τ p' q')
    (h' : Connect X L Z μ U V' B M τ q' r') (hn : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ τ y) :
    Connect X L Z μ U V' B (N+M) τ p' r' := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := h'
  have hh := (he.and hf).mono fun _ h => h.1.2.trans h.2.1.symm
  refine ⟨_,hp.append hq hn hh,?_⟩
  filter_upwards [he,hf,hh] with y he hf hh
  refine ⟨(show concatenate N p q y 0 = p y 0 from ite_eq_left (Nat.cast_nonneg N)).trans he.1,?_⟩
  rw [Nat.cast_add,concatenate,splice_right hh (le_add_of_nonneg_right (Nat.cast_nonneg _)),
    add_sub_cancel_left,hf.2]

lemma Connect.enlarge (h : Connect X L Z μ U V' B N τ p' q')
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), τ y ≤ σ y) : Connect X L Z μ U V' B N σ p' q' := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨p,hp.enlarge he,hh⟩

lemma Connect.congr {x y : ℝ → State} (h : Connect X L Z μ U V' B N τ p' q')
    (he : p' =ᶠ[𝓝[>] 0] x) (hf : q' =ᶠ[𝓝[>] 0] y) :
    Connect X L Z μ U V' B N τ x y := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨p,hp,(hh.and (he.and hf)).mono fun _ h => ⟨h.1.1.trans h.2.1,h.1.2.trans h.2.2⟩⟩

end Cut
end System
end STLC3
