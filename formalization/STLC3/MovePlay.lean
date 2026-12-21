/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JumpPath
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

variable {M₁ M₂ : Move} {O : Outlet}

lemma Connect.small (h : Connect X L Z μ U V' B N τ p' q') :
    Tendsto p' (𝓝[>] 0) (𝓝 0) ∧ Tendsto q' (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨p,hp,he⟩ := h
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  exact ⟨(hp.small.small (f := fun _ => 0) (Eventually.of_forall fun _ => left_mem_Icc.mpr hn)).congr'
    (he.mono fun _ h => h.1),(hp.small.small (f := fun _ => N)
      (Eventually.of_forall fun _ => right_mem_Icc.mpr hn)).congr' (he.mono fun _ h => h.2)⟩

def Direct (X : System m) (L Z : Axis) (μ : ℝ) (U V : Move) (B : Pack E)
    (N : ℕ) (rev : Bool) (τ : ℝ → ℝ) (p q : ℝ → State) :=
  if rev then Connect X L Z μ U V B N τ q p else Connect X L Z μ U V B N τ p q

lemma Direct.small (h : Direct X L Z μ U V' B N rev τ p' q') : Tendsto q' (𝓝[>] 0) (𝓝 0) := by
  cases rev
  · exact (Connect.small h).2
  exact (Connect.small h).1

lemma Direct.append (h : Direct X L Z μ U V' B N rev τ p' q')
    (h' : Direct X L Z μ U V' B M rev τ q' r') (hn : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ τ y) :
    Direct X L Z μ U V' B (N+M) rev τ p' r' := by
  cases rev
  · exact Connect.append h h' hn
  rw [Nat.add_comm]
  exact Connect.append h' h hn

def PlaysMove (X : System m) (L Z : Axis) (μ : ℝ) (U V : Move) (B : Pack E)
    (N : ℕ) (rev : Bool) (M : Move) :=
  ∀ ⦃τ : ℝ → ℝ⦄ ⦃x y : ℝ → State⦄, one.known τ → one.Tuple x → one.Tuple y →
    Tendsto τ (𝓝[>] 0) (𝓝 0) → (∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ τ r) →
    Tendsto x (𝓝[>] 0) (𝓝 0) → (∀ᶠ r in 𝓝[>] (0:ℝ), M (τ r,x r,y r)) →
    Direct X L Z μ U V B N rev τ x y

lemma PlaysMove.seq (h : PlaysMove X L Z μ U V' B N rev M₁)
    (h' : PlaysMove X L Z μ U V' B M rev M₂) (h₁ : Rel M₁) (h₂ : Rel M₂) :
    PlaysMove X L Z μ U V' B (N+M) rev (M₁.seq M₂) := by
  intro τ x y ht hx hy hs hn hz he
  have hp := Func.fst (E := ℝ × State × State) (F := State)
  have a := Func.fst.comp hp
  have b := Func.fst.comp (Func.snd.comp hp)
  have c := Func.snd.comp (Func.snd.comp hp)
  have hu := (h₁.comp (a.prod (b.prod Func.snd))).and (h₂.comp (a.prod (Func.snd.prod c)))
  obtain ⟨w,hw,hv⟩ := hu.select ((one.tuple_scalar ht).prod (hx.prod hy)) he.frequently
  have hd := h ht hx hw hs hn hz (hv.mono fun _ h => h.1)
  exact hd.append (h' ht hw hy hs hn hd.small (hv.mono fun _ h => h.2)) hn

lemma plays_still : PlaysMove X L Z μ U V' B 0 rev Move.still := by
  intro τ x y _ hx _ _ _ ht he
  have he' : x =ᶠ[𝓝[>] 0] y := he
  cases rev
  · exact (connect_idle hx ht X L τ).congr EventuallyEq.rfl he'
  exact (connect_idle hx ht X L τ).congr he' EventuallyEq.rfl

lemma PlaysMove.many {Y : System m} {L' : Axis}
    (h : PlaysMove X L Z μ U V' B 1 rev M₁) (hv : M₁.Valid Y L') (N : ℕ) :
    PlaysMove X L Z μ U V' B N rev (M₁.many N) := by
  induction N with
  | zero => exact plays_still
  | succ n ih =>
    have hh := h.seq ih hv.tame (hv.many n).tame
    rw [Nat.add_comm] at hh
    exact hh

lemma PlaysMove.choose (h : PlaysMove X L Z μ U V' B N rev M₁)
    (h' : PlaysMove X L Z μ U V' B N rev M₂) (h₁ : Rel M₁) :
    PlaysMove X L Z μ U V' B N rev (M₁.choose M₂) := by
  intro τ x y ht hx hy hs hn hz he
  by_cases hh : ∃ᶠ r in 𝓝[>] (0:ℝ), M₁ (τ r,x r,y r)
  · obtain ⟨a,ha⟩ := h₁ one ((one.tuple_scalar ht).prod (hx.prod hy))
    obtain ⟨_,hf,hg⟩ := (hh.and_eventually ha).exists
    exact h ht hx hy hs hn hz (ha.mono fun _ e => e.mpr (hg.mp hf))
  exact h' ht hx hy hs hn hz ((he.and (not_frequently.mp hh)).mono fun _ h =>
    Or.resolve_left h.1 h.2)

end Cut
end System
end STLC3
