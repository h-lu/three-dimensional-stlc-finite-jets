/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastTravel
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


def CloseAt (f : ℝ → ℝ) (p q : ℝ → State) :=
  Tendsto (fun y => ‖q y-p y‖/f y) (𝓝[>] (0:ℝ)) (𝓝 0)

namespace CloseAt

lemma refl (f : ℝ → ℝ) (p : ℝ → State) : CloseAt f p p := by simp [CloseAt]

lemma symm (h : CloseAt f p' q') : CloseAt f q' p' := by
  apply h.congr'
  exact Eventually.of_forall fun y => congrArg (· / f y) (norm_sub_rev ..)

lemma trans (h : CloseAt f p' q') (h' : CloseAt f q' r')
    (hf : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < f y) : CloseAt f p' r' := by
  have ht := h'.add h
  rw [zero_add] at ht
  apply squeeze_zero' _ _ ht
  · exact hf.mono fun _ hy => div_nonneg (norm_nonneg _) hy.le
  filter_upwards [hf] with y hy
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) hy.le

lemma coordinate (h : CloseAt f p' q') (hf : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < f y) (L : Axis) :
    Tendsto (fun y => (L (q' y)-L (p' y))/f y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply small_factor (C := ‖L‖) _ h
  filter_upwards [hf] with y hy
  rw [← map_sub,abs_div,abs_of_pos hy,← Real.norm_eq_abs,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (L.le_opNorm _) hy.le

lemma adjust (h : CloseAt f p' q') (hf : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < f y)
    (hv : Tendsto (fun y => f y/g y) (𝓝[>] (0:ℝ)) (𝓝 c)) : CloseAt g p' q' := by
  have ht := h.mul hv
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [hf] with y hy
  exact div_mul_div_cancel₀ hy.ne'

lemma of_projection (h : ∀ᶠ y in 𝓝[>] (0:ℝ), ‖q' y-p' y‖ ≤ C*|L (q' y)-L (p' y)|)
    (hf : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < f y)
    (ht : Tendsto (fun y => (L (q' y)-L (p' y))/f y) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    CloseAt f p' q' := by
  have hh := ht.abs.const_mul C
  rw [abs_zero,mul_zero] at hh
  apply squeeze_zero' (hf.mono fun _ hy => div_nonneg (norm_nonneg _) hy.le) _ hh
  filter_upwards [hf,h] with y hy hh
  rw [abs_div,abs_of_pos hy,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh hy.le

lemma tangent (h : CloseAt id p' q') (hp : Tangent F a id p') : Tangent F a id q' :=
  hp.close h ⟨identity,tendsto_id⟩

end CloseAt

def turn (rev : Bool) (v : ℝ) := if rev then -v else v

def Directed (X : System m) (L : Axis) (i : Label m) (P : State → ℝ → Prop)
    (t : ℝ) (k n : ℕ) (rev : Bool) (p q : ℝ → State) :=
  if rev then Travels X L i P t k n q p else Travels X L i P t k n p q

namespace Directed
variable (h : Directed X L i P t k n rev p' q')

include h

lemma moves : turn rev (X.speed L i) ≠ 0 := by
  cases rev <;> simp only [Directed,turn,Bool.false_eq_true,↓reduceIte,ne_eq,neg_eq_zero] at *
  · exact h.1
  exact h.1

lemma bound (hp : Tendsto p' (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q' (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[>] (0:ℝ),
      0 ≤ (L (q' y)-L (p' y))*turn rev (X.speed L i) ∧
      ‖q' y - p' y‖ ≤ C*|L (q' y)-L (p' y)| := by
  cases rev
  · exact Travels.bounds h hp
  obtain ⟨C,hC,he⟩ := Travels.bounds h hq
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with y hy
  change 0 ≤ _ * -X.speed L i ∧ _
  rw [mul_neg,← neg_mul,neg_sub,norm_sub_rev,abs_sub_comm]
  exact hy

lemma sweep (hL : L = T F a) (hp : Tendsto p' (𝓝[>] 0) (𝓝 0))
    (hq : Tendsto q' (𝓝[>] 0) (𝓝 0)) (ht : Tangent F a id p') (hk : one.Tuple p')
    (hc : Extent L p' q' β A B') : Sweep X F a i P t k n β A B' := by
  subst L
  cases rev
  · obtain ⟨_,u,hu,he⟩ := (show Travels _ _ _ _ _ _ _ _ _ from h)
    exact sweep_of_leg hp hu ht hk (he.mono fun _ hh => ⟨hh,.inl rfl⟩) hc
  obtain ⟨_,u,hu,he⟩ := (show Travels _ _ _ _ _ _ _ _ _ from h)
  refine sweep_of_leg hq hu ht hk (he.mono fun _ hh => ⟨hh,.inr rfl⟩) ?_
  intro u v hu hv
  filter_upwards [hc _ _ hu hv] with y hc x hx
  rw [uIcc_comm]
  exact hc x hx

end Directed

end Cut
end System
end STLC3
