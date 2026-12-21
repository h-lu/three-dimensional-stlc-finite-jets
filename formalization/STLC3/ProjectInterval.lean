/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerWindow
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


variable {U V' : ℝ → ℝ → State}

/-- Projected fast strip. For every fixed interior pair the threshold
may depend on the pair, including for an interval abutting zero. -/
def Projects (X : System m) (P : State → ℝ → Prop) (t : ℝ) (k n : ℕ) (β A B : ℝ)
    (U : ℝ → ℝ → State) :=
  ∀ a b : ℝ, A < a → b < B → ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ x : ℝ, Inside β a b y x →
    P (U y x) (y^n) ∧ Transit.Remote X t k y (U y x)

lemma Projects.restrict (h : Projects X P t k n β A B' U) (ha : A ≤ a) (hb : b ≤ B') :
    Projects X P t k n β a b U :=
  fun _ _ h₁ h₂ => h _ _ (ha.trans_lt h₁) (h₂.trans_le hb)

lemma Projects.change (h : Projects X P t k n β A B' U)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ x, U y x = V' y x) :
    Projects X P t k n β A B' V' := by
  intro a b ha hb
  filter_upwards [h a b ha hb,he] with y hh he x hx
  rw [← he]; exact hh _ hx

lemma within_twice {Q : ℝ → Prop} (h : ∀ᶠ y in 𝓝[>] (0:ℝ), Q y) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ v : ℝ, 0 < v → v ≤ 2*y → Q v := by
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with y hy v hv he'
  exact he ⟨hv,he'.trans_lt (by linarith only [hy.2])⟩

lemma within_power (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ v : ℝ, 0 < v → v ≤ 2*y → v^(n+1) ≤ y^n := by
  filter_upwards [cost_power n (2^(n+1))] with y hy v hv he
  rw [← mul_pow] at hy
  exact (pow_le_pow_left₀ hv.le he _).trans hy


namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)


theorem overlap_of_projects (h : Thin F α P) (hw : Window l β A B')
    (hu : Projects X P t k (n+1) β A B' (D.line θ f))
    (hv : Projects X P t k (n+1) β A B' (W.line θ g)) :
    D.Overlap W θ f g P t l k n := by
  obtain ⟨η,hη,he⟩ := hw.window
  refine ⟨η,hη,?_⟩
  intro ρ hρ
  obtain ⟨a,b,ha,hb,he⟩ := he ρ hρ
  filter_upwards [he,within_twice ((hu a b ha hb).and (hv a b ha hb)),
    within_power n,self_mem_nhdsWithin] with y he hh hl hy
  obtain ⟨u,v,hb,he⟩ := he
  refine ⟨u,v,hb,?_⟩
  intro x hx
  obtain ⟨hx,he⟩ := he x hx
  have hs (w : ℝ) (hw : |w-y| ≤ η*y) :
      (P (D.line θ f w x) (y^n) ∧ P (W.line θ g w x) (y^n)) ∧
      Remote X t k w (D.line θ f w x) ∧ Remote X t k w (W.line θ g w x) := by
    obtain ⟨hp,hb,he⟩ := he w hw
    obtain ⟨hu,hv⟩ := hh w hp hb
    exact ⟨⟨h.enlarge (hu x he).1 (hl w hp hb),h.enlarge (hv x he).1 (hl w hp hb)⟩,
      (hu x he).2,(hv x he).2⟩
  exact ⟨hx,⟨fun _ h => (hs _ h).1.1,fun _ h => (hs _ h).1.2⟩,
    (hs y (by rw [sub_self,abs_zero]; exact (mul_pos hη.1 hy).le)).2⟩

end Transit

end Cut
end System
end STLC3
