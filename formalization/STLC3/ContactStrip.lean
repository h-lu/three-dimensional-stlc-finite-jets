/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ContactGrid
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n d : ℕ} {c : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mid (H : ContactSequence A) (n : ℕ) := (H.k n + H.k (n+1))/2

lemma lt_mid (H : ContactSequence A) (n : ℕ) : H.k n < H.mid n := by
  unfold mid
  linarith only [H.strict (Nat.lt_succ_self n)]

lemma mid_lt (H : ContactSequence A) (n : ℕ) : H.mid n < H.k (n+1) := by
  unfold mid
  linarith only [H.strict (Nat.lt_succ_self n)]

def strip (H : ContactSequence A) (n : ℕ) (r : ℝ) :=
  Icc (H.P (n+1) r - r^(H.mid n:ℝ)) (H.P (n+1) r + r^(H.mid n:ℝ))

lemma mem_strip : z ∈ H.strip n r ↔ |z-H.P (n+1) r| ≤ r^(H.mid n:ℝ) := by
  rw [strip,mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma center_mem (H : ContactSequence A) (n : ℕ) (hr : 0 < r) : H.P (n+1) r ∈ H.strip n r :=
  mem_strip.mpr (by rw [sub_self,abs_zero]; positivity)

lemma strip_small (H : ContactSequence A) (n : ℕ) (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ H.strip n r, |z| ≤ b := by
  have hp : (0:ℝ) < H.mid n := by exact_mod_cast (H.pos n).trans (H.lt_mid n)
  have ht := (H.puiseux (n+1)).limit.abs.add (power_zero hp)
  rw [abs_zero,add_zero] at ht
  filter_upwards [ht.eventually_le_const hb] with r hr z hz
  have h := abs_le.mp (mem_strip.mp hz)
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,hr,le_abs_self (H.P (n+1) r),neg_le_abs (H.P (n+1) r)]

lemma constant_on_interval {I : Set ℝ} {P : ℝ → Prop} (hc : IsPreconnected I)
    (h : ∀ z ∈ I, z ∉ frontier {y | P y}) :
    ∀ u ∈ I, ∀ v ∈ I, P u ↔ P v := by
  let S := {y | P y}
  have he : I ⊆ interior S ∪ interior Sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun z hz => h z hz
  have hd : Disjoint (interior S) (interior Sᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  intro u hu v hv
  rcases hc.subset_or_subset isOpen_interior isOpen_interior hd he with h₁|h₂
  · exact iff_of_true (interior_subset (h₁ hu)) (interior_subset (h₁ hv))
  exact iff_of_false (interior_subset (h₂ hu)) (interior_subset (h₂ hv))

/-- A single strip works for every fixed parameter, including
arbitrary real level sets. The radial threshold may depend on it. -/
theorem Bounded.fixed (h : H.Bounded) {P : (E × ℝ) × ℝ → Prop} (hp : Rel P) :
    ∃ n : ℕ, ∀ x, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ H.strip n r, ∀ v ∈ H.strip n r,
      P ((x,r),u) ↔ P ((x,r),v) := by
  obtain ⟨m,f,hf,he⟩ := hp.boundary_list
  obtain ⟨d,hd,hh⟩ := uniform_grid hf
  obtain ⟨n,_,hn,hl⟩ := h.miss hd 0
  refine ⟨n,?_⟩
  intro x
  have hv (i : Fin m) := separate_grid hd hn (fun j => hl j (Nat.zero_le _)) (hh i x)
    ((hf i one ((one.tuple_const x).prod regular.point)).scalar) (H.lt_mid n)
  filter_upwards [eventually_all.mpr hv] with r hr
  apply constant_on_interval isPreconnected_Icc
  intro z hz ht
  obtain ⟨i,rfl⟩ := he _ z ht
  exact (hr i).not_ge (mem_strip.mp hz)

end ContactSequence

end Study
end System
end STLC3
