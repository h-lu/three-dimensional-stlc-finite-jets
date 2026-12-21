/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndependentSign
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

variable {T φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

def Excludes (F : Frame) (X : System m) (P : (ℝ → State) → Prop) :=
  ∃ (S : X.Supply) (U : X.opposite.Supply), ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ a d : ℝ, ∀ Q, P Q →
    (∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S.sets τ, 0 < F.gain a x (Q s)) ∨
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ U.sets τ, 0 < F.gain d (Q s) x

lemma Excludes.union {P R : (ℝ → State) → Prop} (hp : Excludes F X P) (hr : Excludes F X R) :
    Excludes F X (fun Q => P Q ∨ R Q) := by
  obtain ⟨S,U,h⟩ := hp
  obtain ⟨S',U',h'⟩ := hr
  refine ⟨S.union S',U.union U',?_⟩
  filter_upwards [h,h'] with τ h h' a d Q he
  rcases he with he|he
  · exact (h a d Q he).imp
      (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨Or.inl hx.1,hx.2⟩)
      (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨Or.inl hx.1,hx.2⟩)
  exact (h' a d Q he).imp
    (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨Or.inr hx.1,hx.2⟩)
    (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨Or.inr hx.1,hx.2⟩)

lemma Excludes.mono {P R : (ℝ → State) → Prop} (hp : Excludes F X P) (h : ∀ Q, R Q → P Q) :
    Excludes F X R := by
  obtain ⟨S,U,hp⟩ := hp
  exact ⟨S,U,hp.mono fun _ hs a d Q hq => hs a d Q (h Q hq)⟩

lemma Excludes.some {ι : Type} [Finite ι] {P : ι → (ℝ → State) → Prop}
    (h : ∀ i, Excludes F X (P i)) : Excludes F X (fun Q => ∃ i, P i Q) := by
  choose S U he using h
  refine ⟨System.Supply.pool S,System.Supply.pool U,?_⟩
  filter_upwards [eventually_all.mpr he] with τ hs a d Q hq
  obtain ⟨i,hi⟩ := hq
  exact (hs i a d Q hi).imp
    (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨System.Supply.in_pool S i τ hx.1,hx.2⟩)
    (fun hh => hh.mono fun _ hx => hx.imp fun _ hx => ⟨System.Supply.in_pool U i τ hx.1,hx.2⟩)

lemma gain_flip (F : Frame) (a : ℝ) (x y : State) : F.flip.gain a x y = F.gain a y x := by
  rw [Frame.gain,Frame.gain,Frame.flip_Z,Frame.flip_Z,Frame.flip_P,Frame.flip_P,norm_sub_rev]
  ring

theorem independent_exclusion (hf : F.Z (X.vertex i 0) = 0)
    (hg : F.Z (X.vertex j 0) = 0) (ha : Apart F (X.vertex i 0) (X.vertex j 0)) (hb : 0 ≤ b) :
    Excludes F X (fun Q => Opposed F X i j Q b) := by
  obtain ⟨U⟩ := Anchor.exists_of_fast ha hf
  obtain ⟨V⟩ := Anchor.exists_of_fast ha.symm hg
  obtain ⟨C,hc⟩ := exists_gt (max 1 (max (2*b*‖F.P (X.vertex i 0)‖)
    (2*b*‖F.P (X.vertex j 0)‖)))
  obtain ⟨h₀,h₁,h₂⟩ := (max_lt_iff.mp hc).imp_right max_lt_iff.mp
  have hp := zero_le_one.trans h₀.le
  obtain ⟨S,hs⟩ := U.independent V h₀
  obtain ⟨R,hr⟩ := U.reverse.independent V.reverse h₀
  refine ⟨S,R,?_⟩
  filter_upwards [hs,hr] with τ hs hr a d Q h
  obtain ⟨N,hn⟩ := h.adverse
  obtain ⟨O⟩ := h.left
  obtain ⟨O'⟩ := h.right
  have hu := O.estimate U hb h₂
  have hv := O'.estimate V hb h₁
  rcases U.orient V h with ⟨ht,ha⟩|⟨ht,ha⟩
  · exact Or.inl (hs a Q N hn ht ha (U.bounded_of V hp ht hu) (V.bounded_of U hp ha hv))
  right
  simpa only [gain_flip] using (hr d Q _ hn.reverse ht ha
    (U.bounded_reverse V hp ht hu) (V.bounded_reverse U hp ha hv))

end MonotoneChart
end STLC3
