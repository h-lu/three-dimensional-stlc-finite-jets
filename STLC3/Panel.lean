/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Pieces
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


lemma choose_eventually {α β : Type*} [Nonempty β] {l : Filter α} {Q : α → β → Prop}
    (h : ∀ᶠ x in l, ∃ y, Q x y) : ∃ f : α → β, ∀ᶠ x in l, Q x (f x) := by
  classical
  have hc (x : α) : ∃ y, (∃ z, Q x z) → Q x y := by
    by_cases he : ∃ z, Q x z
    · exact ⟨_,fun _ => he.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun h => (he h).elim⟩
  choose f hf using hc
  exact ⟨f,h.mono fun _ h => hf _ h⟩

structure Panel (X : System m) (L : Axis) (P : State → ℝ → Prop) (t : ℝ) (k n N : ℕ)
    (p : ℝ → ℝ → State) (τ ξ G : ℝ → ℝ) : Prop where
  known : KnownCurve p
  small : Confined N p
  parts : Parts X L N p τ ξ
  pace : Pace τ ξ G
  seen : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, Seen X P t k n y (p y s)


namespace Panel
variable (h : Panel X (T F a) P t k n N p₀ τ ξ G)
include h


lemma clipped (rev : Bool) (hu : one.known u') (hv : one.known v')
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), Boundaries N (u' y) (v' y)) (j : ℕ) :
    Node (sample N rev p₀ u' v' j) := sample_node h.known h.small hu hv he rev j

lemma slow_edge (rev : Bool) (hj : j' < N)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), Boundaries N (u' y) (v' y))
    (hs : ∀ᶠ y in 𝓝[>] (0:ℝ), SlowPiece (p₀ y) (slot N rev j')
      ((slot N rev j':ℝ)+1) (τ y) (ξ y)) :
    SlowChange G (sample N rev p₀ u' v' j') (sample N rev p₀ u' v' (j'+1)) := by
  apply h.pace.change
  filter_upwards [he,hs,h.pace.nonneg] with y he hs hn
  have hc := hs.clipped he.2.1 hn.1 hn.2
  have hm := clip_mono (u' y) (v' y) (lt_add_one (slot N rev j' : ℝ)).le
  have ha := hc _ (left_mem_Icc.mpr hm) _ (right_mem_Icc.mpr hm)
  have hb := hc _ (right_mem_Icc.mpr hm) _ (left_mem_Icc.mpr hm)
  rw [← cursor_left rev hj,← cursor_right rev hj] at ha hb
  cases rev
  · exact ha
  exact hb

lemma fast_edge (rev : Bool) (hj : j' < N)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), Boundaries N (u' y) (v' y))
    (hi : X.speed (T F a) i ≠ 0)
    (hs : ∀ᶠ y in 𝓝[>] (0:ℝ), FastPiece X i (p₀ y) (slot N rev j')
      ((slot N rev j':ℝ)+1) (τ y)) :
    Directed X (T F a) i P t k n rev (sample N rev p₀ u' v' j')
      (sample N rev p₀ u' v' (j'+1)) := by
  let s := fun y => clip (u' y) (v' y) (slot N rev j')
  let r := fun y => clip (u' y) (v' y) ((slot N rev j' : ℝ)+1)
  have hl : Tendsto (fun y => p₀ y (s y)) (𝓝[>] 0) (𝓝 0) := by
    apply h.small.small
    filter_upwards [he] with y hy
    exact Icc_subset_Icc hy.1 hy.2.2 (clip_mem hy.2.1 _)
  have hw : ∀ᶠ y in 𝓝[>] (0:ℝ), ∃ d ∈ Icc 0 (τ y),
      Flight X i P t k n y (p₀ y (s y)) (p₀ y (r y)) d := by
    filter_upwards [hs,he,h.seen,h.pace.nonneg,hl.eventually X.evolve_zero_time]
      with y hh hy hv hn hz
    exact hh.clip_flight hy.2.1 hn.1 (fun w hw => hv w (Icc_subset_Icc hy.1 hy.2.2 hw)) (hz _)
  obtain ⟨d,hd⟩ := choose_eventually hw
  have ht := squeeze_zero' (hd.mono fun _ h => h.1.1) (hd.mono fun _ h => h.1.2) h.pace.small
  simp only [s,r,← cursor_left rev hj,← cursor_right rev hj] at hd
  cases rev
  · exact (show Travels _ _ _ _ _ _ _ _ _ from ⟨hi,d,ht,hd.mono fun _ hh => hh.2⟩)
  exact (show Travels _ _ _ _ _ _ _ _ _ from ⟨hi,d,ht,hd.mono fun _ hh => hh.2⟩)

lemma edges (rev : Bool)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), Boundaries N (u' y) (v' y)) :
    ∀ j < N, Edge X (T F a) P t k n rev G (sample N rev p₀ u' v' j)
      (sample N rev p₀ u' v' (j+1)) := by
  intro j hj
  rcases h.parts (slot N rev j) (slot_lt rev hj) with hs | ⟨i,hi,hh⟩
  · exact .inl (h.slow_edge rev hj he hs)
  exact .inr ⟨i,h.fast_edge rev hj he hi hh⟩


end Panel

end Cut
end System
end STLC3
