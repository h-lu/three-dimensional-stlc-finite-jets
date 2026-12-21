/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InitialChain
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

def Side (rev : Bool) (F : Frame) (a : ℝ) (p : ℝ → State) (u v : ℝ) (west : Bool) :=
  if rev then Arrives F a p u v west else Leaves F a p u v west

lemma Excursion.head (h : Excursion F a p' u v) (rev : Bool) : Visit F a (p' (headAt rev u v)) :=
  by cases rev; exact h.start; exact h.finish

lemma Excursion.tail (h : Excursion F a p' u v) (rev : Bool) : Visit F a (p' (tailAt rev u v)) :=
  by cases rev; exact h.finish; exact h.start

lemma FirstLevel.clip (he : FirstLevel rev f u v c s) (hb : Boundaries N u v) :
    Boundaries N (headAt rev u s) (headAt rev s v) ∧
    headAt rev (headAt rev u s) (headAt rev s v) = headAt rev u v ∧
    tailAt rev (headAt rev u s) (headAt rev s v) = s := by
  cases rev
  · exact ⟨⟨hb.1,he.1.1,he.1.2.trans hb.2.2⟩,rfl,rfl⟩
  exact ⟨⟨hb.1.trans he.1.1,he.1.2,hb.2.2⟩,rfl,rfl⟩

lemma Excursion.side (h : Excursion F a p' u v) (hc : 0 < c)
    (he : FirstLevel rev (fun t => Y F (p' t)) u v c s)
    (hm : t ∈ Icc (headAt rev u s) (headAt rev s v)) (ht : 0 < turn west (T F a (p' t))) :
    Side rev F a p' u v west := by
  have hn : t ≠ headAt rev u v := fun hh => by
    rw [hh,(h.head rev).1,turn_zero] at ht
    exact lt_irrefl _ ht
  cases rev
  · change t ∈ Icc u s at hm
    refine ⟨t,⟨lt_of_le_of_ne hm.1 (Ne.symm hn),hm.2.trans he.1.2⟩,ht,?_⟩
    exact fun r hr => hc.trans_le (he.2.2 r ⟨hr.1,hr.2.trans (hm.2.trans he.1.2)⟩
      (hr.2.trans hm.2))
  change t ∈ Icc s v at hm
  refine ⟨t,⟨he.1.1.trans hm.1,lt_of_le_of_ne hm.2 hn⟩,ht,?_⟩
  exact fun r hr => hc.trans_le (he.2.2 r ⟨he.1.1.trans (hm.1.trans hr.1),hr.2⟩
    (hm.1.trans hr.1))


namespace Panel
variable (h : Panel X (T F a) P t k n N p₀ τ ξ G)
include h

lemma depart (hs : NoSweep X F a P t (l+1) k n) (hu : one.known u') (hv : one.known v')
    (ha : ∀ᶠ y in 𝓝[>] (0:ℝ), Boundaries N (u' y) (v' y) ∧
      Excursion F a (p₀ y) (u' y) (v' y) ∧ Y F (p₀ y (headAt rev (u' y) (v' y))) = y ∧
      G y = |Y F (p₀ y (tailAt rev (u' y) (v' y)))-y| ∧ y^l ≤ G y)
    (ht : Tangent F a id (fun y => p₀ y (headAt rev (u' y) (v' y)))) :
    ∃ west, Departure X F a P t k n rev west ∧
      ∀ᶠ y in 𝓝[>] (0:ℝ), Side rev F a (p₀ y) (u' y) (v' y) west := by
  have hf := first_test (h.known.coord (Y F)) rev hu hv (one.div identity (one.const 2))
  obtain ⟨w,hw,he⟩ := hf.choose (Eventually.frequently (by
    filter_upwards [ha,self_mem_nhdsWithin] with y hy hp
    apply first_level ((Y F).continuous.comp_continuousOn hy.2.1.cont) hy.1.2.1
    change y/2 ≤ Y F (p₀ y (headAt rev (u' y) (v' y)))
    rw [hy.2.2.1]
    exact half_le_self (le_of_lt hp)))
  let u₁ := fun y => headAt rev (u' y) (w y)
  let v₁ := fun y => headAt rev (w y) (v' y)
  have hb : ∀ᶠ y in 𝓝[>] (0:ℝ), Boundaries N (u₁ y) (v₁ y) :=
    (he.and ha).mono fun _ h => (h.1.clip h.2.1).1
  let z := sample N rev p₀ u₁ v₁
  have hz : z 0 =ᶠ[𝓝[>] 0] fun y => p₀ y (headAt rev (u' y) (v' y)) := by
    filter_upwards [he,ha,hb] with y hy ha hh
    exact congrArg (p₀ y) ((cursor_start rev hh.1 hh.2.2 hh.2.1).trans (hy.clip ha.1).2.1)
  have hc : InitialChain X F a P t l k n rev N G z := by
    refine ⟨fun j _ => h.clipped rev (known_head rev hu hw.scalar) (known_head rev hw.scalar hv)
      hb j,?_,?_,ha.mono fun _ e => e.2.2.2.2,h.edges rev hb⟩
    · exact Tendsto.congr' (hz.symm.mono fun _ e => by simp only [e]) ht
    filter_upwards [he,ha,hb,hz] with y he ha hh hz
    have hn : z N y = p₀ y (w y) := congrArg (p₀ y)
      ((cursor_end rev hh.1 hh.2.2 hh.2.1).trans (he.clip ha.1).2.2)
    rw [hz]
    refine ⟨(ha.2.1.head rev).1,ha.2.2.1,?_⟩
    unfold radiusDiff
    rw [hn]
    rcases he.2.1 with h'|h'
    · rw [h']
      exact .inr ⟨(ha.2.1.tail rev).1,ha.2.2.2.1⟩
    exact .inl h'
  obtain ⟨j,_,west,c,hc,hw,hd⟩ := hc.wide hs
  refine ⟨west,hd,?_⟩
  filter_upwards [he,ha,hb,hw,self_mem_nhdsWithin] with y he ha hb hw hy
  exact ha.2.1.side (half_pos (show 0 < y from hy)) he (cursor_mem N rev hb.2.1 j)
    ((mul_pos hc hy).trans hw)

end Panel

end Cut
end System
end STLC3
