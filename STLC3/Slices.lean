/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackPower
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

def ConeJump (Z : Axis) (μ : ℝ) (x y : State) :=
  0 ≤ Z (y-x) ∧ ‖y-x‖ ≤ μ * Z (y-x)

lemma cone_refl (Z : Axis) (μ : ℝ) (p : State) : ConeJump Z μ p p := by simp [ConeJump]

/-- The larger comparison moves allow the true reverse of a
restricted piece. The analytic replay family omits jumps. -/
structure SliceMove (U V : Move) (Z : Axis) (μ : ℝ) (B : Pack E) (t : ℝ)
    (x y : State) : Prop where
  forward : U (t,x,y)
  backward : V (t,y,x)
  replay : B.Pass t x y 0 ∨ (ConeJump Z μ x y ∧ B.Pass t x x 0)

lemma SliceMove.pass (h : SliceMove U V' Z μ B t p q) (he : 0 ≤ ε)
    (hh : ConeJump Z μ p q → ‖q-p‖ ≤ ε) : B.Pass t p q ε := by
  rcases h.replay with h|⟨hj,h⟩
  · exact h.enlarge he
  exact (h.target (show ‖p-q‖ ≤ ε by rw [norm_sub_rev]; exact hh hj)).enlarge (by simp)

def Slices (U V : Move) (Z : Axis) (μ : ℝ) (B : Pack E) (t : ℝ)
    (N : ℕ) (p : ℝ → State) :=
  ∀ j : ℕ, j < N → ∀ u ∈ Icc (j:ℝ) (j+1), ∀ v ∈ Icc u (j+1),
    SliceMove U V Z μ B t (p u) (p v)

lemma slot_cover (hn : 0 < N) (hs : s ∈ Icc (0:ℝ) N) :
    ∃ j : ℕ, j < N ∧ s ∈ Icc (j:ℝ) (j+1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hh : (N:ℝ) ≤ s
    · exact ⟨N,Nat.lt_succ_self _,hh,by simpa using hs.2⟩
    have hn' : 0 < N := Nat.pos_of_ne_zero (fun h => hh (by simpa [h] using hs.1))
    obtain ⟨j,hj,he⟩ := ih hn' ⟨hs.1,le_of_not_ge hh⟩
    exact ⟨j,by omega,he⟩

lemma Slices.clip (h : Slices U V' Z μ B t N p') (hb : Boundaries N u v) (hj : j' < N) :
    SliceMove U V' Z μ B t (p' (Cut.clip u v j')) (p' (Cut.clip u v ((j':ℝ)+1))) := by
  rcases clip_travel (lt_add_one (j':ℝ)).le hb.2.1 with hh|hh
  · rw [← hh]
    obtain ⟨j,hj,he⟩ := slot_cover (Nat.zero_le _ |>.trans_lt hj)
      (Icc_subset_Icc hb.1 hb.2.2 (clip_mem hb.2.1 (j':ℝ)))
    exact h _ hj _ he _ ⟨le_rfl,he.2⟩
  have hm := clip_mono u v (lt_add_one (j':ℝ)).le
  exact h _ hj _ ⟨hh.1,hm.trans hh.2⟩ _ ⟨hm,hh.2⟩

lemma chain_moves (h : ∀ j < N, SliceMove U V' Z μ B t (z₀ j) (z₀ (j+1))) :
    U.many N (t,z₀ 0,z₀ N) ∧ V'.many N (t,z₀ N,z₀ 0) := by
  induction N with
  | zero => exact ⟨rfl,rfl⟩
  | succ N ih =>
    obtain ⟨hl,hr⟩ := ih (fun j hj => h j (by omega))
    have hh := h N (Nat.lt_succ_self _)
    exact ⟨Move.many_add hl (k := 1) ⟨_,hh.forward,rfl⟩,⟨_,hh.backward,hr⟩⟩

lemma Slices.travel (h : Slices U V' Z μ B t N p') (hb : Boundaries N u v) :
    U.many N (t,p' u,p' v) ∧ V'.many N (t,p' v,p' u) := by
  let z := fun j : ℕ => p' (Cut.clip u v j)
  have hm := chain_moves (N := N) (z₀ := z) (U := U) (V' := V') (Z := Z)
    (μ := μ) (B := B) (t := t) (fun j hj => by simpa only [z,Nat.cast_succ] using h.clip hb hj)
  simpa only [z,Nat.cast_zero,clip_low hb.1,clip_high hb.2.2 hb.2.1] using hm

lemma Slices.replay (h : Slices U V' Z μ B t N p') (hb : Boundaries N u v)
    (hp : B.Power N B' t δ) (he : ε ∈ Icc 0 δ)
    (hs : ∀ s ∈ Icc (0:ℝ) N, ‖p' s‖ ≤ δ)
    (hj : ∀ s ∈ Icc (0:ℝ) N, ∀ r ∈ Icc (0:ℝ) N, ConeJump Z μ (p' s) (p' r) →
      ‖p' r - p' s‖ ≤ ε) :
    B'.Pass t (p' u) (p' v) (3^N*ε) := by
  let z := fun j : ℕ => p' (Cut.clip u v j)
  have hm (w : ℝ) := Icc_subset_Icc hb.1 hb.2.2 (clip_mem hb.2.1 w)
  have hh := hp z (fun j _ => hs _ (hm j)) ε he (fun j h' => by
    simp only [z,Nat.cast_succ]
    exact (h.clip hb h').pass he.1 (hj _ (hm _) _ (hm _)))
  simpa only [z,Nat.cast_zero,clip_low hb.1,clip_high hb.2.2 hb.2.1] using hh

end Cut
end System
end STLC3
