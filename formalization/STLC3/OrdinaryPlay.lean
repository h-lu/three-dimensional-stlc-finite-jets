/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VertexPiece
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

lemma ordinary_select (ht : one.known τ) (hx : one.Tuple p') (hy : one.Tuple q')
    (hs : Tendsto τ (𝓝[>] 0) (𝓝 0)) (hz : Tendsto p' (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), Move.ordinary X (τ r,p' r,q' r)) :
    ∃ (i : Label m) (d : ℝ → ℝ), one.known d ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), d r ∈ Icc 0 (τ r)) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), leg X i (p' r,d r) = q' r) := by
  have hi : ∃ i : Label m, ∃ᶠ r in 𝓝[>] (0:ℝ),
      ∃ d ∈ Icc 0 (τ r), leg X i (p' r,d) = q' r := by
    rw [← frequently_exists]
    exact he.frequently
  obtain ⟨i,hi⟩ := hi
  obtain ⟨G,hg,ha⟩ := analytic_germ (leg_analytic X i)
  have hu := uniform_leg hz hs ha
  have hh := Func.fst (E := ℝ × State × State) (F := ℝ)
  have a := Func.snd (E := ℝ × State × State) (F := ℝ)
  have x := Func.fst.comp (Func.snd.comp hh)
  have y := Func.snd.comp (Func.snd.comp hh)
  have hr := (((Func.const 0).le a).and (a.le (Func.fst.comp hh))).and
    ((hg.comp (x.prod a)).eq y)
  obtain ⟨d,hd,hh⟩ := hr.select ((one.tuple_scalar ht).prod (hx.prod hy))
    ((hi.and_eventually hu).mono fun r h => by
      obtain ⟨⟨d,hd,hg⟩,hu⟩ := h
      exact ⟨d,hd,(hu d (by rw [abs_of_nonneg hd.1]; exact hd.2)).symm.trans hg⟩)
  refine ⟨i,d,hd.scalar,hh.mono fun _ h => h.1,?_⟩
  filter_upwards [hh,hu] with r h hu
  exact (hu _ (by rw [abs_of_nonneg h.1.1]; exact h.1.2)).trans h.2

lemma ordinary_forward (hg : Generic F X a) (μ : ℝ) :
    Playable X (T F a) F.Z μ 1 false (Move.ordinary X) := by
  obtain ⟨K,hK⟩ := kit_vertices X F.Z μ
  refine ⟨K,?_⟩
  intro τ x y ht hx hy hs _ hz he
  obtain ⟨i,d,hd,hr,he⟩ := ordinary_select ht hx hy hs hz he
  obtain ⟨p,hp⟩ := vertex_arc X i hx hz hd hs hr
  exact hp.connect (hK i) (hg.transverse i) he

lemma ordinary_backward (hg : Generic F X a) (μ : ℝ) :
    Playable X (T F a) F.Z μ 1 true (Move.ordinary X.opposite) := by
  obtain ⟨K,hK⟩ := kit_vertices X F.Z μ
  refine ⟨K,?_⟩
  intro τ x y ht hx hy hs _ hz he
  obtain ⟨i,d,hd,hr,he⟩ := ordinary_select ht hx hy hs hz he
  have hu := squeeze_zero' (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2) hs
  have hq : Tendsto y (𝓝[>] 0) (𝓝 0) :=
    ((X.opposite.evolve_tendsto (corner_cube i)).comp (hu.prodMk_nhds hz)).congr' he
  obtain ⟨p,hp⟩ := vertex_arc X i hy hq hd hs hr
  apply hp.connect (hK i) (hg.transverse i)
  filter_upwards [he,(hu.prodMk_nhds hz).eventually (X.opposite.opposite_cancel (corner_cube i))]
    with r he hh
  rw [opposite_opposite] at hh
  rw [← he]
  exact hh

lemma Playable.localEq (h : Playable X L Z μ N rev M₁)
    (he : M₁.LocalEq M₂ δ) (hd : 0 < δ) : Playable X L Z μ N rev M₂ := by
  apply h.weaken
  filter_upwards [closedBall_mem_nhds (0:ℝ × State) hd] with z hz ht y hy
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_of_nonneg ht] at hz
  exact (he ⟨ht,hz.1⟩ hz.2).mpr hy

end Cut
end System
end STLC3
