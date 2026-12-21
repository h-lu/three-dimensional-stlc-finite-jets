/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Panel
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


lemma Edge.gap_congr (h : Edge X L P t k n rev G p' q') (he : G =ᶠ[𝓝[>] 0] f) :
    Edge X L P t k n rev f p' q' := by
  rcases h with ⟨τ,ht,hh,hb⟩|hi
  · exact .inl ⟨τ,ht,hh.congr' (he.mono fun _ hh => by simp only [hh]),hb⟩
  exact .inr hi

/-- The sampled chain may stop at the first descent to half the
initial radius instead of reaching the terminal visit. -/
structure InitialChain (X : System m) (F : Frame) (a : ℝ) (P : State → ℝ → Prop)
    (t : ℝ) (l k n : ℕ) (rev : Bool) (N : ℕ) (G : ℝ → ℝ) (z : ℕ → ℝ → State) : Prop where
  node : ∀ j ≤ N, Node (z j)
  start : Tangent F a id (z 0)
  visits : ∀ᶠ y in 𝓝[>] (0:ℝ),
    T F a (z 0 y) = 0 ∧ Y F (z 0 y) = y ∧
    (Y F (z N y) = y/2 ∨ (T F a (z N y) = 0 ∧ G y = radiusDiff F N z y))
  gap : ∀ᶠ y in 𝓝[>] (0:ℝ), y^l ≤ G y
  edge : ∀ j < N, Edge X (T F a) P t k n rev G (z j) (z (j+1))

namespace InitialChain
variable (h : InitialChain X F a P t l k n rev N G z')
include h

lemma pos : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y :=
  (h.gap.and eventually_mem_nhdsWithin).mono fun _ he => (pow_pos he.2 _).trans_le he.1

lemma tangent {d : ℕ} (hd : d ≤ N) (hl : ∀ j ≤ d, Level (T F a) (z' j) 1 0) :
    Tangent F a id (z' d) := by
  induction d with
  | zero => exact h.start
  | succ d ih =>
    exact (h.edge d hd).tangent (h.node d (by omega)) (h.node _ hd)
      (ih (by omega) (fun j hj => hl j (by omega))) h.pos (hl _ le_rfl)

lemma not_narrow (hs : NoSweep X F a P t (l+1) k n) :
    ¬ ∀ j ≤ N, Level (T F a) (z' j) 1 0 := by
  intro hl
  have ht := (h.tangent le_rfl hl).axis (Y F)
  simp only [id_eq,point_Y] at ht
  have hv : ∀ᶠ y in 𝓝[>] (0:ℝ), T F a (z' N y) = 0 ∧ G y = radiusDiff F N z' y := by
    filter_upwards [h.visits,ht.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
      self_mem_nhdsWithin] with y he hy hr
    rw [lt_div_iff₀ hr] at hy
    exact he.2.2.resolve_left (fun hh => by linarith only [hh,hy])
  have hc : Course X F a P t l k n rev N z' := by
    refine ⟨h.node,h.start,?_,?_,?_⟩
    · exact (h.visits.and hv).mono fun _ h => ⟨h.1.1,h.1.2.1,h.2.1⟩
    · exact (h.gap.and hv).mono fun _ h => h.1.trans_eq h.2.2
    exact fun j hj => (h.edge j hj).gap_congr (hv.mono fun _ h => h.2)
  exact hc.not_narrow hs hl

lemma wide (hs : NoSweep X F a P t (l+1) k n) :
    ∃ j ≤ N, ∃ west : Bool, ∃ c : ℝ, 0 < c ∧ Wide (T F a) (z' j) west c ∧
        Departure X F a P t k n rev west := by
  classical
  have he := h.not_narrow hs
  push Not at he
  have hb := Nat.find_spec he
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h₀
    exact hb.2 (by rw [h₀]; exact Level.at_one h.start))
  have ht : Tangent F a id (z' j) := by
    apply h.tangent (by omega)
    intro r hr
    by_contra hn
    exact Nat.find_min he (show r < Nat.find he by omega) ⟨by omega,hn⟩
  rw [hj] at hb
  obtain ⟨west,c,hc,hw⟩ := wide_of_not_level (h.node _ hb.1).known hb.2
  exact ⟨_,hb.1,west,c,hc,hw,(h.edge j hb.1).departure (h.node j (by omega))
    (h.node _ hb.1) ht h.pos hc hw⟩

end InitialChain

end Cut
end System
end STLC3
