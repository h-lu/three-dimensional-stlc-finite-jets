/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JumpKit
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

def LetterReady (K : Kit X Z) (μ : ℝ) (i : Label m) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ x y : State, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
    ∀ d ∈ Icc 0 t, leg X i (x,d) = y → SliceMove K.plus K.minus Z μ K.pack t x y

lemma LetterReady.expand (h : LetterReady K μ i) (he : K.Expands J μ) : LetterReady J μ i := by
  filter_upwards [h,he] with t ht hu
  obtain ⟨δ,hδ,ht⟩ := ht
  obtain ⟨r,hr,hu⟩ := hu
  refine ⟨_,lt_min hδ hr,?_⟩
  intro x y hx hy d hd hh
  rw [le_min_iff] at hx hy
  exact hu _ _ hx.2 hy.2 (ht _ _ hx.1 hy.1 d hd hh)

lemma vertex_uses (i : Label m) (hd : 0 < δ) (he : (Move.ordinary X).LocalEq U δ) :
    (Pack.vertex X i).Uses U := by
  filter_upwards [closedBall_mem_nhds (0:ℝ × State) hd] with z hz ht p hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_of_nonneg ht] at hz
  exact (he ⟨ht,hz.1⟩ hz.2).mp ⟨i,z.1*p,
    ⟨mul_nonneg ht hp.1,mul_le_of_le_one_right ht hp.2⟩,rfl⟩

lemma vertex_pads (X : System m) (i : Label m) : Pads (Pack.vertex X i) := by
  filter_upwards [(continuousAt_snd (p := (0:ℝ × State))).tendsto.eventually X.evolve_zero_time]
    with z hz _
  exact pass_zero.mpr ⟨0,left_mem_Icc.mpr zero_le_one,by
    change X.evolve (corner_cube i) (z.1*0) z.2 = z.2
    rw [mul_zero,hz]⟩

lemma kit_one (X : System m) (Z : Axis) (μ : ℝ) (i : Label m) :
    ∃ K : Kit X Z, LetterReady K μ i := by
  obtain ⟨U,r,hr,hu,he⟩ := Move.ordinary_valid X Z
  obtain ⟨V,s,hs,hv,hf⟩ := Move.ordinary_valid X.opposite (-Z)
  let K : Kit X Z := ⟨ℝ,U,V,Pack.vertex X i,hu,hv,vertex_uses i hr he,vertex_pads X i⟩
  obtain ⟨δ,hδ,hx⟩ := Metric.eventually_nhds_iff_ball.mp (X.opposite_cancel (corner_cube i))
  let ρ := min (min r s) (δ/2)
  have hρ : 0 < ρ := lt_min (lt_min hr hs) (half_pos hδ)
  have h₁ : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : ρ ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨K,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  refine ⟨ρ,hρ,?_⟩
  intro x y hx' hy d hd hh
  have hz : X.opposite.evolve (corner_cube i) d y = x := by
    rw [← hh]
    apply hx (d,x)
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg hd.1]
    exact max_lt (hd.2.trans_lt (ht.2.trans h₃)) (hx'.trans_lt h₃)
  refine ⟨(he ⟨ht.1.le,ht.2.le.trans h₁⟩ (hx'.trans h₁)).mp ⟨i,d,hd,hh⟩,
    (hf ⟨ht.1.le,ht.2.le.trans h₂⟩ (hy.trans h₂)).mp ⟨i,d,hd,hz⟩,.inl ?_⟩
  refine pass_zero.mpr ⟨d/t,⟨div_nonneg hd.1 ht.1.le,(div_le_one ht.1).mpr hd.2⟩,?_⟩
  change leg X i (x,t*(d/t)) = y
  rwa [mul_div_cancel₀ _ ht.1.ne']

lemma kit_vertices (X : System m) (Z : Axis) (μ : ℝ) :
    ∃ K : Kit X Z, ∀ i, LetterReady K μ i := by
  classical
  have h (s : Finset (Label m)) : ∃ K : Kit X Z, ∀ i ∈ s, LetterReady K μ i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨jumpKit X Z μ,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨K,hK⟩ := ih
      obtain ⟨J,hJ⟩ := kit_one X Z μ i
      refine ⟨K.join J,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hJ.expand (K.right J μ)
      exact (hK j hj).expand (K.left J μ)
  obtain ⟨K,hK⟩ := h Finset.univ
  exact ⟨K,fun i => hK i (Finset.mem_univ _)⟩

end Cut
end System
end STLC3
