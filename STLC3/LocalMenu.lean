/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SourceMenu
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

variable {H₀ : ContactSequence A'} {i₀ : ℕ} {A₀ : Study} {β₀ : ℚ}

variable {K J : Kit X Z}

variable {S₁ S₂ : ℝ → Set State} {M₃ M₄ : Move}


def Included (M N : Move) := ∀ᶠ z in 𝓝 (0:ℝ × State),
  0 ≤ z.1 → ∀ y, M (z.1,z.2,y) → N (z.1,z.2,y)

namespace Included

lemma refl (M : Move) : Included M M := Eventually.of_forall fun _ _ _ => id

lemma of_local (hd : 0 < δ) (he : M₁.LocalEq M₂ δ) : Included M₁ M₂ := by
  filter_upwards [closedBall_mem_nhds (0:ℝ × State) hd] with z hz ht y hy
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_of_nonneg ht] at hz
  exact (he ⟨ht,hz.1⟩ hz.2).mp hy

lemma choose (h : Included M₁ M₂) (h' : Included M₃ M₄) :
    Included (M₁.choose M₃) (M₂.choose M₄) := by
  filter_upwards [h,h'] with z h h' ht y
  exact Or.imp (h ht y) (h' ht y)

lemma seq (h : Included M₁ M₂) (h' : Included M₃ M₄)
    (hv : M₂.Valid X Z) : Included (M₁.seq M₃) (M₂.seq M₄) := by
  obtain ⟨R,C,r,hr⟩ := hv.local_bound
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp h'
  have ht := (show Continuous (fun z : ℝ × State => C*z.1 + ‖z.2‖) by fun_prop).tendsto 0
  have hs := ht.eventually_lt_const (show C*(0:ℝ × State).1+‖(0:ℝ × State).2‖ < δ by
    simpa using hδ)
  filter_upwards [h,closedBall_mem_nhds (0:ℝ × State) hr.rad,hs,ball_mem_nhds _ hδ]
    with z h hz hh hb ht y hy
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_of_nonneg ht] at hz
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hb
  obtain ⟨x,hx,hy⟩ := hy
  have hm := h ht _ hx
  have hu := hr.dist ⟨ht,hz.1⟩ hz.2 hm
  refine ⟨x,hm,he (a := (z.1,x)) ?_ ht _ hy⟩
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  exact ⟨hb.1,(norm_le_norm_sub_add _ z.2).trans_lt
    ((add_le_add hu le_rfl).trans_lt hh)⟩

lemma many (h : Included M₁ M₂) (hv : M₂.Valid X Z) (N : ℕ) :
    Included (M₁.many N) (M₂.many N) := by
  induction N with
  | zero => exact refl _
  | succ _ ih => exact h.seq ih hv

lemma subset (h : Included M₁ M₂) (h₁ : ∀ z, M₂ z → M₃ z) : Included M₁ M₃ := by
  filter_upwards [h] with z hz ht y hy
  exact h₁ _ (hz ht y hy)

end Included

/-- A move may be specified by its actual local formula. The
globally tame representative only needs to contain that formula
on a neighborhood of the zero budget and zero initial point. -/
def Menu (X : System m) (L Z : Axis) (μ : ℝ) (rev : Bool) (M : Move) :=
  ∃ M' : Move, M'.Valid (if rev then X.opposite else X) (if rev then -Z else Z) ∧
    Playable X L Z μ 1 rev M' ∧ Included M M'

lemma Menu.choose (h : Menu X L Z μ rev M₁) (h' : Menu X L Z μ rev M₂) :
    Menu X L Z μ rev (M₁.choose M₂) := by
  obtain ⟨U,hu,hp,he⟩ := h
  obtain ⟨V,hv,hq,hf⟩ := h'
  exact ⟨_,hu.choose hv,hp.choose hq hu.tame,he.choose hf⟩

lemma menu_forward (hg : Generic F X a) (hc : c ≤ μ) :
    Menu X (T F a) F.Z μ false ((Move.ordinary X).choose (Move.jumps F.Z c)) := by
  obtain ⟨U,r,hr,hu,he⟩ := Move.ordinary_valid X F.Z
  have h₁ : Menu X (T F a) F.Z μ false (Move.ordinary X) :=
    ⟨U,hu,(ordinary_forward hg _).localEq he hr,Included.of_local hr he⟩
  exact h₁.choose ⟨_,Move.jumps_valid X F.Z c,jump_forward _ _ _ hc,Included.refl _⟩

lemma menu_backward (hg : Generic F X a) (hc : c ≤ μ) :
    Menu X (T F a) F.Z μ true ((Move.ordinary X.opposite).choose (Move.jumps (-F.Z) c)) := by
  obtain ⟨U,r,hr,hu,he⟩ := Move.ordinary_valid X.opposite (-F.Z)
  have h₁ : Menu X (T F a) F.Z μ true (Move.ordinary X.opposite) :=
    ⟨U,hu,(ordinary_backward hg _).localEq he hr,Included.of_local hr he⟩
  exact h₁.choose ⟨_,Move.jumps_valid X.opposite (-F.Z) c,jump_backward _ _ _ hc,Included.refl _⟩

end Cut
end System
end STLC3
