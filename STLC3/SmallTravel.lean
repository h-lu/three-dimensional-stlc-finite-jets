/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleDistance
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


/-- Definable nodes with small position. -/
structure Node (p : ℝ → State) : Prop where
  known : one.Tuple p
  small : Tendsto p (𝓝[>] 0) (𝓝 0)

def SlowChange (G : ℝ → ℝ) (p q : ℝ → State) :=
  ∃ τ : ℝ → ℝ, Tendsto τ (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => τ y*y/G y) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ᶠ y in 𝓝[>] (0:ℝ), ‖q y-p y‖ ≤ τ y*(‖p y‖+y)

def Edge (X : System m) (L : Axis) (P : State → ℝ → Prop)
    (t : ℝ) (k n : ℕ) (rev : Bool) (G : ℝ → ℝ) (p q : ℝ → State) :=
  SlowChange G p q ∨ ∃ i, Directed X L i P t k n rev p q

lemma SlowChange.distance (h : SlowChange G p' q') (hp : Tangent F a id p')
    (hG : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y) : CloseAt id p' q' ∧ CloseAt G p' q' := by
  obtain ⟨τ,hτ,hg,he⟩ := h
  have ht : Tendsto (fun y => ‖p' y‖/y) (𝓝[>] (0:ℝ)) (𝓝 ‖point F a (1,0)‖) := by
    apply hp.norm.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [id_eq,norm_smul,norm_inv,Real.norm_of_nonneg (le_of_lt hy),div_eq_inv_mul]
  have hx := ht.add_const 1
  constructor
  · have hb := hτ.mul hx
    rw [zero_mul] at hb
    apply squeeze_zero' _ _ hb
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_nonneg (norm_nonneg _) (le_of_lt hy)
    filter_upwards [he,self_mem_nhdsWithin] with y he hy
    change 0 < y at hy
    exact (div_le_div_of_nonneg_right he hy.le).trans_eq (by field_simp)
  have hb := hg.mul hx
  rw [zero_mul] at hb
  apply squeeze_zero' (hG.mono fun _ hy => div_nonneg (norm_nonneg _) hy.le) _ hb
  filter_upwards [he,hG,self_mem_nhdsWithin] with y he hG hy
  change 0 < y at hy
  exact (div_le_div_of_nonneg_right he hG.le).trans_eq (by field_simp)

def Level (L : Axis) (p : ℝ → State) (β c : ℝ) := Rate (fun y => L (p y)) β c

lemma Level.delta (h : Level L p' β c) (h' : Level L q' β d) :
    Rate (fun y => L (q' y)-L (p' y)) β (d-c) := by
  simpa only [Level,Rate,sub_div] using! (show Rate _ _ _ from h').sub (show Rate _ _ _ from h)

lemma Level.equal (h : Level L p' β c) (h' : Level L q' β d)
    (he : CloseAt (fun y => y^β) p' q') : c = d := by
  have ht := he.coordinate (eventually_mem_nhdsWithin.mono fun _ h =>
    Real.rpow_pos_of_pos (show (0:ℝ) < _ from h) β) L
  exact (sub_eq_zero.mp ((h.delta h').unique ht)).symm

lemma Level.at_one (h : Tangent F a id p') : Level (T F a) p' 1 0 := by
  apply Rate.one_iff.mpr
  simpa only [point_T,id_eq] using h.axis (T F a)

namespace Edge

variable (h : Edge X (T F a) P t k n rev G p' q')

include h

lemma tangent (hp : Node p') (hq : Node q') (ht : Tangent F a id p')
    (hG : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y)
    (hy : Level (T F a) q' 1 0) : Tangent F a id q' := by
  rcases h with hs|⟨i,hi⟩
  · exact (hs.distance ht hG).1.tangent ht
  obtain ⟨_,_,he⟩ := hi.bound hp.small hq.small
  have hb := (Level.at_one ht).delta hy
  rw [sub_zero] at hb
  exact (CloseAt.of_projection (he.mono fun _ h => h.2) eventually_mem_nhdsWithin
    (Rate.one_iff.mp hb)).tangent ht

lemma quiet (hp : Node p') (hq : Node q') (ht : Tangent F a id p')
    (hG : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y) (hg : Rate G β d)
    (hu : Level (T F a) p' β c) (hv : Level (T F a) q' β c) :
    CloseAt (fun y => y^β) p' q' := by
  rcases h with hs|⟨i,hi⟩
  · exact (hs.distance ht hG).2.adjust hG hg
  obtain ⟨_,_,he⟩ := hi.bound hp.small hq.small
  have hb := hu.delta hv
  rw [sub_self] at hb
  exact CloseAt.of_projection (he.mono fun _ h => h.2)
    (eventually_mem_nhdsWithin.mono fun _ h => Real.rpow_pos_of_pos (show (0:ℝ) < _ from h) β) hb

end Edge

end Cut
end System
end STLC3
