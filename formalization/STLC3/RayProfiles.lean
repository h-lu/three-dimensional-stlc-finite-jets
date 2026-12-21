/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileMenu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System.Cut

open Tame RayHeight Motion.Profile
variable {m : ℕ} {X : System m} {F : Frame} {Z : Axis} {μ a b : ℝ}
    {M₁ M₂ : Move} {S₁ S₂ : ℝ → Set State}

/-- Any finite list of the piece types in Definition 5.1. Different
profiles may use different parameter spaces and input lists. -/
inductive Pieces (X : System m) (Z : Axis) (μ : ℝ) : Move → Prop
  | vertex : Pieces X Z μ (Move.ordinary X)
  | jump (c : ℝ) (hc : c ≤ μ) : Pieces X Z μ (Move.jumps Z c)
  | profile {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (D : Formula E ι) {v : ι → Input m}
      (hv : ∀ i, InCube (v i)) (h : D.Slow X v) :
      Pieces X Z μ (D.test hv X)
  | either {U V : Move} (h : Pieces X Z μ U) (h' : Pieces X Z μ V) :
      Pieces X Z μ (U.choose V)

lemma Pieces.forward (h : Pieces X F.Z μ M₁) (hg : Generic F X a) :
    Menu X (T F a) F.Z μ false M₁ := by
  induction h with
  | vertex =>
    obtain ⟨U,r,hr,hu,he⟩ := Move.ordinary_valid X F.Z
    exact ⟨U,hu,(ordinary_forward hg _).localEq he hr,Included.of_local hr he⟩
  | jump c hc => exact ⟨_,Move.jumps_valid X F.Z c,jump_forward _ _ _ hc,Included.refl _⟩
  | profile D hv h => exact Formula.menu_forward h hv _ _ _
  | either _ _ h h' => exact h.choose h'

lemma Pieces.backward (h : Pieces X.opposite (-F.Z) μ M₂) (hg : Generic F X a) :
    Menu X (T F a) F.Z μ true M₂ := by
  induction h with
  | vertex =>
    obtain ⟨U,r,hr,hu,he⟩ := Move.ordinary_valid X.opposite (-F.Z)
    exact ⟨U,hu,(ordinary_backward hg _).localEq he hr,Included.of_local hr he⟩
  | jump c hc => exact ⟨_,Move.jumps_valid X.opposite (-F.Z) c,jump_backward _ _ _ hc,Included.refl _⟩
  | profile D hv h =>
    have hs := Formula.opposite_slow h
    rw [opposite_opposite] at hs
    exact Formula.menu_backward hs hv _ _ _
  | either _ _ h h' => exact h.choose h'

/-- Ray comparison for ordinary vertices, jumps, and arbitrary finite
families of the mixed squared analytic profiles in either direction. -/
theorem ray_profiles (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬X.PowerBall) (hg : Generic F X a) (hn : Distinct X (T F a))
    (hs : X.Sources S₁) (hu : X.opposite.Sources S₂) (hp : 0 < b)
    (hl : Pieces X F.Z μ M₁) (hr : Pieces X.opposite (-F.Z) μ M₂) (N M : ℕ) :
    ∃ A, RayTests A X F a b S₁ S₂ (M₁.many N) (M₂.many M) := by
  let γ := max μ (F.invNorm*(b⁻¹+1))
  have hu' {Y : System m} {H : Axis} {U : Move} (h : Pieces Y H μ U) : Pieces Y H γ U := by
    induction h with
    | vertex => exact .vertex
    | jump c hc => exact .jump c (hc.trans (le_max_left _ _))
    | profile D hv h => exact .profile D hv h
    | either _ _ h h' => exact .either h h'
  exact ray_menus ho hX hfail hg hn hs hu hp (le_max_right _ _)
    ((hu' hl).forward hg) ((hu' hr).backward hg) N M

end System.Cut

end STLC3
