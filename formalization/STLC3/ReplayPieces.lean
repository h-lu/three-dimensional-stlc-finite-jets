/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalMoves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion.Profile.Formula
open STLC3.System
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {v : ι → Input m} {x y : State} {t : ℝ}

lemma test_iff (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m) (ht : 0 ≤ t) :
    D.test hv X (t,x,y) ↔ D.capped.relation hv X (t,x,y) := by
  refine ⟨D.subset hv X _,?_⟩
  rintro ⟨w,hw,he⟩
  refine ⟨w.1,hw.1,w.2.2,abs_le.mpr hw.2.2,t*w.2.1,
    ⟨mul_nonneg ht hw.2.1.1,mul_le_of_le_one_right ht hw.2.1.2⟩,?_⟩
  simp only [Device.run,cap_eq] at he
  exact he

lemma test_model [FiniteDimensional ℝ E] (D : Formula E ι) (hv : ∀ i, InCube (v i))
    (X : System m) (Z : Axis) : (D.test hv X).LocalModel X Z := by
  obtain ⟨M,r,hr,hm,he⟩ := D.capped.valid hv X Z
  exact ⟨M,r,hr,hm,fun ht hx => (D.test_iff hv X ht.1).trans (he ht hx)⟩

end Motion.Profile.Formula

namespace System.Cut
variable {m : ℕ} {X : System m} {Z : Axis} {μ : ℝ} {M : Move}

theorem Pieces.model (h : Pieces X Z μ M) : M.LocalModel X Z := by
  induction h with
  | vertex => exact Move.ordinary_valid X Z
  | jump c _ => exact ⟨_,1,one_pos,Move.jumps_valid X Z c,fun _ _ => Iff.rfl⟩
  | profile D hv _ => exact D.test_model hv X Z
  | either _ _ h h' => exact h.choose h'

theorem Pieces.increasing (h : Pieces X Z μ M) : M.Increasing := by
  induction h with
  | vertex =>
    rintro s t x y ht ⟨i,l,hl,he⟩
    exact ⟨i,l,⟨hl.1,hl.2.trans ht⟩,he⟩
  | jump c _ =>
    rintro s t x y ht ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,h₂,h₃.trans ht⟩
  | profile D hv _ =>
    rintro s t x y ht ⟨p,hp,ρ,hρ,l,hl,he⟩
    exact ⟨p,hp,ρ,hρ,l,⟨hl.1,hl.2.trans ht⟩,he⟩
  | either _ _ h h' => exact fun _ _ _ _ ht => Or.imp (h ht) (h' ht)

theorem Pieces.replay (h : Pieces X Z μ M) (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ ∀ ⦃t x y⦄, t ∈ Icc 0 r → ‖x‖ ≤ r → M.many k (t,x,y) →
      ‖y-x‖ ≤ d ∧ ∀ x' : State, ‖x'‖ ≤ r →
        ∃ y', M.many k (t,x',y') ∧ ‖y'-y‖ ≤ 2*‖x'-x‖ := by
  obtain ⟨_,C,r,hb⟩ := (h.model.many k).bound
  have hc := hb.pos
  refine ⟨min r ((min d 1)/C),lt_min hb.rad (by positivity),?_⟩
  intro t x y ht hx hy
  have hh : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hl : C*t ≤ min d 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (ht.2.trans (min_le_right _ _))
  have hx' := hx.trans (min_le_left _ _)
  refine ⟨(hb.dist hh hx' hy).trans (hl.trans (min_le_left _ _)),?_⟩
  intro x' hx''
  obtain ⟨y',hy',he⟩ := hb.change hh hx' hy x' (hx''.trans (min_le_left _ _))
  exact ⟨y',hy',by linarith only [he,norm_le_norm_sub_add (y'-y) (x'-x),
    mul_le_mul_of_nonneg_right (hl.trans (min_le_right _ _)) (norm_nonneg (x'-x))]⟩

end System.Cut
end STLC3
