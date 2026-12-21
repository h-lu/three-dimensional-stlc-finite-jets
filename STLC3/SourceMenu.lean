/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OrdinaryPlay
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

variable {S₁ S₂ : ℝ → Set State} {L : Axis} {O : Outlet} {M : Move}

lemma Sources.union (h : X.Sources S₁) (h' : X.Sources S₂) :
    X.Sources (fun t => S₁ t ∪ S₂ t) := by
  obtain ⟨C,hC,ht⟩ := h.actual
  obtain ⟨D,hD,hs⟩ := h'.actual
  refine ⟨h.tame.union h'.tame,max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ht,hs,self_mem_nhdsWithin] with t ht hs hh
  exact union_subset (ht.trans (X.reachable_mono (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (le_of_lt hh)))) (hs.trans (X.reachable_mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (le_of_lt hh))))

namespace Outlet

def atOrigin (O : Outlet) : Outlet := fun z =>
  O z ∧ (z.2.1 = 0 ∨ z.2.2.1 = z.2.2.2)

lemma Valid.atOrigin (h : O.Valid X L) : O.atOrigin.Valid X L := by
  obtain ⟨R,C,r,hr⟩ := h.local_bound
  have he := Func.snd (E := ℝ) (F := ℝ × State × State)
  have hp := Func.fst.comp (Func.snd.comp he)
  have hq := Func.snd.comp (Func.snd.comp he)
  refine ⟨h.tame.and (((Func.fst.comp he).eq (Func.const 0)).or (hp.eq hq)),
    fun t ht p x => ⟨h.hold t ht p x,.inr rfl⟩,R,C,r,hr.coeff,hr.rad,?_,?_,?_⟩
  · exact fun ht hx he => hr.sound ht hx he.1
  · exact fun ht hx he => hr.dist ht hx he.1
  intro t p x y ht hx hh z hz
  rcases hh.2 with hp|hy
  · obtain ⟨u,hu,he⟩ := hr.change ht hx hh.1 z hz
    exact ⟨u,⟨hu,.inl hp⟩,he⟩
  change x = y at hy
  refine ⟨z,⟨h.hold t ht.1 p z,.inr rfl⟩,?_⟩
  rw [hy,sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg hr.pos.le ht.1) (norm_nonneg _)

lemma atOrigin_follow (h : O.Valid X L) (ht : 0 ≤ t) (hm : M (t,p,q)) (z : ℝ) :
    (O.atOrigin.follow M) (t,z,p,q) := ⟨p,⟨h.hold _ ht _ _,.inr rfl⟩,hm⟩

lemma atOrigin_motion (h : (O.atOrigin.follow M).motion (t,p,q)) : M (t,p,q) := by
  obtain ⟨z,hz,u,⟨_,he⟩,hm⟩ := h
  have hh : p = u := he.resolve_left hz.ne'
  rwa [hh]

end Outlet

end System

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

variable {S₁ S₂ : ℝ → Set State}

def Permits (O : Outlet) (S : ℝ → Set State) (M : Move) :=
  (∀ t : ℝ, 0 ≤ t → ∀ p x y, M (t,x,y) → O (t,p,x,y)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S t, ∀ y, M (t,x,y) → O (t,0,0,y)

lemma Playable.source (h : Playable X L Z μ N rev M₁) {Y : System m} {L' : Axis}
    (hs : Y.Sources S₁) (hm : M₁.Valid Y L') (n : ℕ) :
    ∃ O : Outlet, O.Valid Y L' ∧ Playable X L Z μ N rev O.motion ∧
      Permits O S₁ M₁ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ Y.paths n t, O (t,0,0,x) := by
  obtain ⟨O,hO,ho⟩ := Outlet.sources (hs.union (Y.paths_sources n)) L'
  refine ⟨O.atOrigin.follow M₁,hO.atOrigin.follow hm,h.weaken ?_,⟨?_,?_⟩,?_⟩
  · exact Eventually.of_forall fun _ _ _ => Outlet.atOrigin_motion
  · exact fun _ ht p _ _ hh => Outlet.atOrigin_follow hO ht hh p
  · filter_upwards [ho] with t he x hx y hy
    exact ⟨x,⟨he _ (.inl hx),.inl rfl⟩,hy⟩
  filter_upwards [ho,self_mem_nhdsWithin] with t he ht x hx
  exact ⟨x,⟨he _ (.inr hx),.inl rfl⟩,hm.hold _ _ (le_of_lt ht)⟩

end Cut
end System
end STLC3
