/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowOrders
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

abbrev FastLabel (F : Frame) (X : System m) := {i : Label m // F.P (X.vertex i 0) ≠ 0}

/-- The two fast boxes, their height bounds and the axis orders
are all fixed before selecting a word or a visiting point. -/
structure Atlas (F : Frame) (X : System m) (b : ℝ) where
  box : ∀ j : FastLabel F X, Bool → Channel F X j.val
  bound : FastLabel F X → ℝ
  orders : FastLabel F X → Bool → ↥X.still → ℕ
  valid : ∀ j u v, (box j u).AxisOrder v.val (orders j u v)
  cover : ∀ j : FastLabel F X, ∀ Q, Offset F X j.val Q b → ∃ u,
    Dial ((box j u).Y.A ∘ Q) ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      |(box j u).Y.Z (Q s)| ≤ bound j * (box j u).Y.A (Q s)

lemma Offset.side (O : Offset F X i Q b) (U : Anchor F X i W) :
    Sector F X i W Q ∨ Sector F X i (-W) Q := by
  have ht := U.time.comp_of_eq O.arc O.start
  rcases one.dichotomy (one.const 0) (from_analytic ht).known with hp|hp
  · left
    filter_upwards [hp,O.sign U] with s hp hs
    rw [mul_right_comm] at hs
    exact pos_of_mul_pos_left hs hp
  right
  filter_upwards [hp,O.sign U] with s hp hs
  rw [mul_right_comm] at hs
  have hl := neg_of_mul_pos_left hs hp.le
  rw [show area F (-W) (X.vertex i 0) = -area F W (X.vertex i 0) by
        simpa using area_parallel F (X.vertex i 0) W 1,neg_mul]
  exact neg_pos.mpr hl

lemma Offset.fits (O : Offset F X i Q b) (U : Anchor F X i W) (hd : D.Y = U.triple J)
    (hh : Sector F X i W Q) (hb : 0 ≤ b) (hc : 2*b*‖F.P W‖ < C) :
    Dial (D.Y.A ∘ Q) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), |D.Y.Z (Q s)| ≤ C*D.Y.A (Q s) := by
  have ht : Dial (U.T ∘ Q) := by
    refine ⟨U.time.comp_of_eq O.arc O.start,by simp [O.start,U.time₀],?_⟩
    filter_upwards [hh,O.sign U] with s hp hs
    rw [mul_right_comm] at hs
    exact pos_of_mul_pos_right hs hp.le
  rw [hd]
  refine ⟨ht,?_⟩
  filter_upwards [O.estimate U hb hc,ht.positive] with s hu hp
  rw [abs_of_pos (show 0 < U.T (Q s) from hp)] at hu
  exact hu.le

lemma Atlas.boxes (hf : F.Z (X.vertex i 0) = 0) (hw : F.P (X.vertex i 0) ≠ 0)
    (hb : 0 ≤ b) :
    ∃ (D : Bool → Channel F X i) (C : ℝ), ∀ Q, Offset F X i Q b → ∃ u,
      Dial ((D u).Y.A ∘ Q) ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), |(D u).Y.Z (Q s)| ≤ C * (D u).Y.A (Q s) := by
  let J := along F (F.P (X.vertex i 0))
  have hJ : J (F.point 0 1) = 0 := by simp [J,along_eq,dot]
  have hp : 0 < J (X.vertex i 0) := by unfold J; rw [along_self]; positivity
  obtain ⟨W,hW⟩ := apart_exists hw
  obtain ⟨U⟩ := Anchor.exists_of_fast hW hf
  obtain ⟨V⟩ := Anchor.exists_of_fast (apart_neg hW) hf
  obtain ⟨D,hd⟩ := U.channel hJ hp
  obtain ⟨D',hd'⟩ := V.channel hJ hp
  obtain ⟨C,hC⟩ := exists_gt (2*b*‖F.P W‖)
  refine ⟨fun u => if u then D else D',C,fun Q O => ?_⟩
  rcases O.side U with h|h
  · exact ⟨true,O.fits U hd h hb hC⟩
  exact ⟨false,O.fits V hd' h hb (by simpa using hC)⟩

theorem Atlas.exists_of (ho : F.Oriented X) (hX : X.drift 0 = 0) (hb : 0 ≤ b) :
    Nonempty (Atlas F X b) := by
  choose D C h using fun j : FastLabel F X => boxes (ho.fields hX j.val) j.property hb
  choose k hk using fun j u (v : ↥X.still) => (D j u).axis_order v.property.2.2
  exact ⟨D,C,k,hk,h⟩

namespace Atlas
variable (L : Atlas F X b)
def Far (Q : ℝ → State) :=
  ∃ j u, ∃ v : ↥X.still, (L.box j u).FarTest v.val (L.orders j u v) (L.bound j) Q

theorem excludes : Excludes F X L.Far :=
  Excludes.some fun j => Excludes.some fun u =>
    Excludes.some fun v => (L.valid j u v).excludes v.property.2.1 (L.bound j)

end Atlas
end MonotoneChart
end STLC3
