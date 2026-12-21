/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FirstLevel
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


def clip (u v s : ℝ) := max u (min v s)

lemma clip_mem (h : u ≤ v) (s : ℝ) : clip u v s ∈ Icc u v :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

lemma clip_mono (u v : ℝ) : Monotone (clip u v) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_low (h : s ≤ u) : clip u v s = u :=
  max_eq_left ((min_le_right _ _).trans h)

lemma clip_high (h : v ≤ s) (h' : u ≤ v) : clip u v s = v := by
  rw [clip,min_eq_left h,max_eq_right h']

lemma clip_travel (hs : s ≤ r) (hu : u ≤ v) :
    clip u v s = clip u v r ∨ (s ≤ clip u v s ∧ clip u v r ≤ r) := by
  rcases le_total r u with hr|hr
  · exact .inl ((clip_low (hs.trans hr)).trans (clip_low hr).symm)
  rcases le_total v s with hv|hv
  · exact .inl ((clip_high hv hu).trans (clip_high (hv.trans hs) hu).symm)
  exact .inr ⟨le_max_of_le_right (le_min hv le_rfl),max_le hr (min_le_right _ _)⟩

lemma clip_known (hu : one.known u') (hv : one.known v') (s : ℝ) :
    one.known (fun y => clip (u' y) (v' y) s) := by
  have hh : one.known (fun y => min (v' y) s) := by
    rcases one.dichotomy hv (one.const s) with h|h
    · exact one.congr hv (h.mono fun _ h => (min_eq_left h).symm)
    exact one.congr (one.const s) (h.mono fun _ h => (min_eq_right h.le).symm)
  exact one.max hu hh

def indexAt (N : ℕ) (rev : Bool) (j : ℕ) : ℕ := if rev then N-j else j

def slot (N : ℕ) (rev : Bool) (j : ℕ) := if rev then N-(j+1) else j

def cursor (N : ℕ) (rev : Bool) (u v : ℝ) (j : ℕ) :=
  clip u v (indexAt N rev j)

lemma cursor_mem (N : ℕ) (rev : Bool) (hu : u ≤ v) (j : ℕ) :
    cursor N rev u v j ∈ Icc u v := clip_mem hu _

lemma cursor_start (rev : Bool) (hu : 0 ≤ u) (hv : v ≤ N) (h : u ≤ v) :
    cursor N rev u v 0 = headAt rev u v := by
  cases rev
  · exact clip_low (by simpa [indexAt] using hu)
  exact clip_high (by simpa [indexAt] using hv) h

lemma cursor_end (rev : Bool) (hu : 0 ≤ u) (hv : v ≤ N) (h : u ≤ v) :
    cursor N rev u v N = tailAt rev u v := by
  cases rev
  · exact clip_high hv h
  exact clip_low (by simpa [indexAt] using hu)

lemma slot_lt (rev : Bool) (hj : j' < N) : slot N rev j' < N := by
  cases rev <;> simp only [slot,Bool.false_eq_true,↓reduceIte] <;> omega

lemma cursor_left (rev : Bool) (_hj : j' < N) (u v : ℝ) :
    headAt rev (cursor N rev u v j') (cursor N rev u v (j'+1)) =
      clip u v (slot N rev j') := by
  cases rev <;> rfl

lemma cursor_right (rev : Bool) (hj : j' < N) (u v : ℝ) :
    tailAt rev (cursor N rev u v j') (cursor N rev u v (j'+1)) =
      clip u v ((slot N rev j' : ℝ)+1) := by
  cases rev
  · simp [tailAt,cursor,indexAt,slot]
  simp only [tailAt,cursor,indexAt,slot,↓reduceIte]
  rw [show N-j' = N-(j'+1)+1 by omega,Nat.cast_add,Nat.cast_one]

def Boundaries (N : ℕ) (u v : ℝ) := 0 ≤ u ∧ u ≤ v ∧ v ≤ N

def sample (N : ℕ) (rev : Bool) (p : ℝ → ℝ → State) (u v : ℝ → ℝ) (j : ℕ) (y : ℝ) :=
  p y (cursor N rev (u y) (v y) j)

lemma sample_known (hp : KnownCurve p₀) (hu : one.known u') (hv : one.known v')
    (N : ℕ) (rev : Bool) (j : ℕ) :
    one.Tuple (sample N rev p₀ u' v' j) := hp.at_time (clip_known hu hv _)

def Confined (N : ℕ) (p : ℝ → ℝ → State) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, ‖p r s‖ ≤ δ

lemma Confined.small (hp : Confined N p₀) (hs : ∀ᶠ r in 𝓝[>] (0:ℝ), f r ∈ Icc (0:ℝ) N) :
    Tendsto (fun r => p₀ r (f r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hp _ (half_pos hδ),hs] with r hh he
  rw [dist_zero_right]
  exact (hh _ he).trans_lt (half_lt_self hδ)

lemma sample_node (hp : KnownCurve p₀) (hb : Confined N p₀)
    (hu : one.known u') (hv : one.known v')
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), Boundaries N (u' y) (v' y)) (rev : Bool) (j : ℕ) :
    Node (sample N rev p₀ u' v' j) := by
  refine ⟨sample_known hp hu hv _ _ _,hb.small (f := fun y => cursor N rev (u' y) (v' y) j) ?_⟩
  filter_upwards [he] with y he
  exact Icc_subset_Icc he.1 he.2.2 (cursor_mem _ _ he.2.1 _)

end Cut
end System
end STLC3
