/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.KnownCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Base.Tuple
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {α : Type} {l : Filter α} {K : Base l} {p : α → E × H}

lemma left (h : K.Tuple p) : K.Tuple (fun x => (p x).1) := Func.fst K h
lemma right (h : K.Tuple p) : K.Tuple (fun x => (p x).2) := Func.snd K h

end Tame.Base.Tuple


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


/-- Reference endpoint of an interval in the indicated traversal. -/
def headAt (rev : Bool) (u v : ℝ) := if rev then v else u

def tailAt (rev : Bool) (u v : ℝ) := if rev then u else v

def Earlier (rev : Bool) (u v : ℝ) := if rev then v ≤ u else u ≤ v

def FirstLevel (rev : Bool) (f : ℝ → ℝ) (u v c s : ℝ) :=
  s ∈ Icc u v ∧ (s = tailAt rev u v ∨ f s = c) ∧
    ∀ t ∈ Icc u v, Earlier rev t s → c ≤ f t

lemma first_level {rev : Bool} (hf : ContinuousOn f (Icc u v))
    (hu : u ≤ v) (he : c ≤ f (headAt rev u v)) :
    ∃ s, FirstLevel rev f u v c s := by
  let S := {x | x ∈ Icc u v ∧ f x = c}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hf continuousOn_const) fun _ h => h.1
  have ht : ∃ s ∈ Icc u v, (s = tailAt rev u v ∨ f s = c) ∧
      ∀ w ∈ S, Earlier rev s w := by
    by_cases h : S.Nonempty
    · cases rev
      · obtain ⟨s,hh,h⟩ := hs.exists_isLeast h
        exact ⟨s,hh.1,.inr hh.2,fun _ hw => h hw⟩
      obtain ⟨s,hh,h⟩ := hs.exists_isGreatest h
      exact ⟨s,hh.1,.inr hh.2,fun _ hw => h hw⟩
    exact ⟨tailAt rev u v,by cases rev; exact right_mem_Icc.mpr hu; exact left_mem_Icc.mpr hu,
      .inl rfl,fun _ hw => (h ⟨_,hw⟩).elim⟩
  obtain ⟨s,hs,hs',hm⟩ := ht
  refine ⟨s,hs,hs',?_⟩
  intro t ht hh
  by_contra! hn
  cases rev
  · obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc_right ht.2))
      (show c ∈ Icc (f t) (f u) from ⟨hn.le,he⟩)
    have hw'' : s ≤ w := hm w ⟨⟨hw.1,hw.2.trans ht.2⟩,hw'⟩
    exact hn.ne (by rw [le_antisymm ((show t ≤ s from hh).trans hw'') hw.2,hw'])
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc ht.2 (hf.mono (Icc_subset_Icc_left ht.1))
    (show c ∈ Icc (f t) (f v) from ⟨hn.le,he⟩)
  have hw'' : w ≤ s := hm w ⟨⟨ht.1.trans hw.1,hw.2⟩,hw'⟩
  exact hn.ne (by rw [le_antisymm hw.1 (hw''.trans (show s ≤ t from hh)),hw'])

lemma known_head (rev : Bool) (hu : one.known u') (hv : one.known v') :
    one.known (fun y => headAt rev (u' y) (v' y)) := by cases rev; exact hu; exact hv

lemma known_tail (rev : Bool) (hu : one.known u') (hv : one.known v') :
    one.known (fun y => tailAt rev (u' y) (v' y)) := by cases rev; exact hv; exact hu

lemma first_test {p : ℝ → ℝ → ℝ} (hp : KnownCurve p) (rev : Bool)
    (hu : one.known u') (hv : one.known v') (hc : one.known G) :
    VectorTest one (fun y => FirstLevel rev (p y) (u' y) (v' y) (G y)) := by
  have h₁ : VectorTest one (fun y s => ∀ t ∈ Icc (u' y) (v' y),
      Earlier rev t s → G y ≤ p y t) := by
    apply VectorTest.forall_last
    intro β l K e he hK x hx
    have hs := hx.left.scalar
    have ht := hx.right.scalar
    have h₁ := (K.le (hK hu) ht).map₂ (K.le ht (hK hv)) And
    have h₂ : Sturm.Fixed l (fun i => Earlier rev (x i).2 (x i).1) := by
      cases rev; exact K.le ht hs; exact K.le hs ht
    have h₃ := K.le (hK hc) (hp K he hK ht).scalar
    exact h₁.map₂ (h₂.map₂ h₃ (fun a b => a → b)) (fun a b => a → b)
  intro β l K e he hK s hs
  have ht := (K.le (hK hu) hs.scalar).map₂ (K.le hs.scalar (hK hv)) And
  have h₂ := (K.eq hs.scalar (hK (known_tail rev hu hv))).map₂
    (K.eq (hp K he hK hs.scalar).scalar (hK hc)) Or
  exact ht.map₂ (h₂.map₂ (h₁ K he hK hs) And) And


end Cut
end System
end STLC3
