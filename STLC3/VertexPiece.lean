/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VertexArc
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

namespace VertexArc
variable (h : VertexArc X i p' σ τ p₀)
include h

lemma shift : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    leg X i (p₀ r u,(v-u)*σ r) = p₀ r v := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (X.evolve_add (corner_cube i))
  filter_upwards [h.range,h.eq,h.time.eventually_lt_const hδ,
    h.start.norm.eventually_lt_const (by simpa using hδ : ‖(0:State)‖ < δ)]
    with r hr he ht hx u hu v hv
  have hm := time_one hu hr.1
  have hh := hb (u*σ r,(v-u)*σ r,p' r) (by
    rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hm.1]
    exact max_lt (hm.2.trans_lt (hr.2.trans_lt ht)) (max_lt
      ((time_diff hu hv hr.1).trans_lt (hr.2.trans_lt ht)) hx))
  dsimp only at hh
  rw [show u*σ r+(v-u)*σ r = v*σ r by ring] at hh
  rw [he _ hu,he _ hv]
  exact hh.symm

omit h in
lemma time_interval (hd : 0 ≤ d) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc u 1) :
    (v-u)*d ∈ Icc 0 d :=
  time_one ⟨sub_nonneg.mpr hv.1,by linarith only [hu.1,hv.2]⟩ hd

lemma fast : ∀ᶠ r in 𝓝[>] (0:ℝ), FastPiece X i (p₀ r) 0 1 (τ r) := by
  filter_upwards [h.shift,h.range] with r hh hr u hu v hv
  refine ⟨_,Icc_subset_Icc_right hr.2 (time_interval hr.1 hu hv),
    hh u hu v ⟨hu.1.trans hv.1,hv.2⟩,?_⟩
  intro w hw
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hv.1
    (show ContinuousOn (fun x => (x-u)*σ r) _ by fun_prop)
    (show w ∈ Icc ((u-u)*σ r) ((v-u)*σ r) by simpa using hw)
  exact ⟨x,hx,by rw [← he]; exact (hh _ hu _ (Icc_subset_Icc hu.1 hv.2 hx)).symm⟩

lemma slow (hi : X.vertex i 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), SlowPiece (p₀ r) 0 1 (C*τ r) 0 := by
  obtain ⟨C,hc,he⟩ := slow_leg hi
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨C,hc,?_⟩
  filter_upwards [h.small _ (half_pos hδ),h.time.eventually_lt_const hδ,h.range,h.shift]
    with r hs ht hr hh u hu v hv
  have hd := (time_diff hu hv hr.1).trans hr.2
  have hl := hb (p₀ r u,(v-u)*σ r) (by
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt ((hs u (by simpa using hu)).trans_lt (half_lt_self hδ)) (hd.trans_lt ht))
  dsimp only at hl
  rw [hh _ hu _ hv] at hl
  rw [add_zero]
  exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le) (norm_nonneg _))

lemma slices (hK : LetterReady K μ i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), Slices K.plus K.minus Z μ K.pack t 1 (p₀ r) := by
  filter_upwards [hK,self_mem_nhdsWithin] with t hK ht
  obtain ⟨δ,hδ,hs⟩ := hK
  filter_upwards [h.fast,h.small δ hδ,h.time.eventually_le_const (show 0 < t from ht)]
    with r hf hb hr j hj u hu v hv
  have h₁ := hb u (slot_in hj hu)
  have h₂ := hb v (slot_in hj ⟨hu.1.trans hv.1,hv.2⟩)
  have hj' : j = 0 := by omega
  subst j
  simp only [Nat.cast_zero,zero_add] at hu hv
  obtain ⟨d,hd,he,_⟩ := hf _ hu _ hv
  exact hs _ _ h₁ h₂ d (Icc_subset_Icc_right hr hd) he

lemma connect (hK : LetterReady K μ i) (hi : X.speed L i = 0 → X.vertex i 0 = 0)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), leg X i (p' r,σ r) = q' r) :
    Connect X L Z μ K.plus K.minus K.pack 1 τ p' q' := by
  refine ⟨p₀,⟨h.known,h.small,by simpa using h.cont,h.slices hK,?_⟩,?_⟩
  · by_cases hv : X.speed L i = 0
    · obtain ⟨C,hc,hs⟩ := h.slow (hi hv)
      refine ⟨C,hc,?_⟩
      intro j hj
      have hh : j = 0 := by omega
      left
      simpa [hh] using hs
    refine ⟨1,one_pos,?_⟩
    intro j hj
    have hh : j = 0 := by omega
    refine .inr (.inl ⟨i,hv,?_⟩)
    simpa [hh] using h.fast
  filter_upwards [h.eq,h.start.eventually X.evolve_zero_time,he] with r ha hz he
  rw [Nat.cast_one,ha _ (left_mem_Icc.mpr zero_le_one),zero_mul,
    ha _ (right_mem_Icc.mpr zero_le_one),one_mul,he]
  exact ⟨hz _,rfl⟩

end VertexArc

end Cut
end System
end STLC3
