/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Elapsed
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
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

open CutField

def Channel.Straight (D : Channel F X i) :=
  ∀ᶠ x in 𝓝 (0:State), rate X i D.Y.T x = 1

lemma Anchor.straight (U : Anchor F X i W) :
    ∃ D : Channel F X i, D.Straight ∧ D.Y.A = U.T ∧ D.Y.Z = U.Z := by
  let J := dual F W (X.vertex i 0)
  have hp : J (X.vertex i 0) = 1 := dual_unit U.apart.symm
  obtain ⟨H⟩ := transit_exists (X := X) (i := i) (L := J) (hp.trans_ne one_ne_zero)
  let L := fderiv ℝ (elapsed H) 0
  have hL : L (F.point 0 1) = 0 := elapsed_flat H (dual_up _ _ _)
  have hE : L (X.vertex i 0) = 1 := (elapsed_rate H).self_of_nhds
  obtain ⟨B,hB⟩ := U.channel hL (by rw [hE]; exact one_pos)
  let Y : Coordinates :=
    ⟨elapsed H,U.T,U.Z,⟨elapsed_zero H,U.time₀,U.height₀⟩,elapsed_an H,U.time,U.height⟩
  have hd : HasFDerivAt Y.read B.L.toContinuousLinearMap 0 := by
    have he : B.L.toContinuousLinearMap = L.prod ((dual F (X.vertex i 0) W).prod F.Z) := by
      have hu := B.inv.forward
      rw [hB] at hu
      exact hu.unique (L.hasFDerivAt.prodMk (U.dt.prodMk U.dz))
    rw [he]
    exact (elapsed_an H).differentiableAt.hasFDerivAt.prodMk (U.dt.prodMk U.dz)
  obtain ⟨I,hI⟩ := Coordinates.inverse hd
  exact ⟨⟨Y,I,B.L,hI,B.up,U.dz,zero_lt_one.trans_eq hE.symm,U.hold_t,U.hold_z⟩,elapsed_rate H,rfl,rfl⟩

lemma Atlas.straight_boxes (hf : F.Z (X.vertex i 0) = 0) (hw : F.P (X.vertex i 0) ≠ 0)
    (hb : 0 ≤ b) :
    ∃ (D : Bool → Channel F X i) (C : ℝ), (∀ u, (D u).Straight) ∧
      ∀ Q, Offset F X i Q b → ∃ u,
        Dial ((D u).Y.A ∘ Q) ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), |(D u).Y.Z (Q s)| ≤ C*(D u).Y.A (Q s) := by
  obtain ⟨W,hW⟩ := apart_exists hw
  obtain ⟨U⟩ := Anchor.exists_of_fast hW hf
  obtain ⟨V⟩ := Anchor.exists_of_fast (apart_neg hW) hf
  obtain ⟨D,hd,h₁,h₂⟩ := U.straight
  obtain ⟨D',hd',h₁',h₂'⟩ := V.straight
  obtain ⟨C,hC⟩ := exists_gt (2*b*‖F.P W‖)
  refine ⟨fun u => if u then D else D',C,?_,fun Q O => ?_⟩
  · intro u
    cases u
    · exact hd'
    exact hd
  have hs {W : State} (U : Anchor F X i W) (hh : Sector F X i W Q)
      (hc : 2*b*‖F.P W‖ < C) :
      Dial (U.T ∘ Q) ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), |U.Z (Q s)| ≤ C*U.T (Q s) := by
    have ht : Dial (U.T ∘ Q) := by
      refine ⟨U.time.comp_of_eq O.arc O.start,by simp [O.start,U.time₀],?_⟩
      filter_upwards [hh,O.sign U] with s hp hs
      rw [mul_right_comm] at hs
      exact pos_of_mul_pos_right hs hp.le
    refine ⟨ht,?_⟩
    filter_upwards [O.estimate U hb hc,ht.positive] with s hu hp
    rw [abs_of_pos (show 0 < U.T (Q s) from hp)] at hu
    exact hu.le
  rcases O.side U with h|h
  · exact ⟨true,by simpa [h₁,h₂] using hs U h hC⟩
  exact ⟨false,by simpa [h₁',h₂'] using hs V h (by simpa using hC)⟩

def Atlas.Straight (L : Atlas F X b) := ∀ j u, (L.box j u).Straight

theorem Atlas.straight (ho : F.Oriented X) (hX : X.drift 0 = 0) (hb : 0 ≤ b) :
    ∃ L : Atlas F X b, L.Straight := by
  choose D C h using fun j : FastLabel F X => straight_boxes (ho.fields hX j.val) j.property hb
  choose k hk using fun j u (v : ↥X.still) => (D j u).axis_order v.property.2.2
  exact ⟨⟨D,C,k,hk,fun j => (h j).2⟩,fun j => (h j).1⟩

end MonotoneChart
end STLC3
