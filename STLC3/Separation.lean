/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Orbit
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ} {X : System m} {P : Axis} {v : State}

/-- Lineality space of the analytic-word cone. -/
def lineality (X : System m) : Submodule ℝ State where
  carrier := {v | X.WordCone v ∧ X.WordCone (-v)}
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨hx.add hy,by rw [neg_add]; exact hx'.add hy'⟩
  zero_mem' := ⟨X.wordCone_zero,by simpa using X.wordCone_zero⟩
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    exact ⟨hx.signed_smul hx' r,by rw [← neg_smul]; exact hx.signed_smul hx' (-r)⟩

theorem initialSpace_le (hX : X.drift 0 = 0) : X.initialSpace ≤ X.lineality :=
  fun _ h => ⟨wordCone_of_mem_initialSpace hX h,
    wordCone_of_mem_initialSpace hX (X.initialSpace.neg_mem h)⟩

def Pointed (X : System m) (P : Axis) : Prop :=
  ∀ v ∈ X.lineality, P v = 0 → v = 0

lemma Pointed.convex (h : X.Pointed P) :
    Convex ℝ {v : State | X.WordCone v ∧ P v = 0 ∧ v ≠ 0} := by
  apply convex_iff_pairwise_pos.mpr
  rintro x ⟨hx,hx',hx₀⟩ y ⟨hy,hy',_⟩ _ a b ha hb _
  refine ⟨(hx.smul ha.le).add (hy.smul hb.le),by simp [hx',hy'],?_⟩
  intro he
  have hm : -(a • x) = b • y := (neg_eq_of_add_eq_zero_right he)
  have ht : a • x ∈ X.lineality := ⟨hx.smul ha.le,hm.symm ▸ hy.smul hb.le⟩
  exact smul_ne_zero ha.ne' hx₀ (h _ ht (by simp [hx']))

lemma Pointed.separate (h : X.Pointed P) (s : Finset State) :
    ∃ L : Axis, ∀ v ∈ s, X.WordCone v → P v = 0 → v ≠ 0 → 0 < L v := by
  let A := {v : State | X.WordCone v ∧ P v = 0 ∧ v ≠ 0}
  let B := (s : Set State) ∩ A
  have hf : B.Finite := s.finite_toSet.inter_of_left _
  have h₀ : (0:State) ∉ convexHull ℝ B := by
    intro hz
    exact (convexHull_min (show B ⊆ A from inter_subset_right) h.convex hz).2.2 rfl
  obtain ⟨L,u,hL,he⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ B)
    (hf.isClosed_convexHull ℝ) h₀
  rw [map_zero] at hL
  exact ⟨L,fun v hv hv' hp hn => hL.trans (he v (subset_convexHull ℝ B ⟨hv,hv',hp,hn⟩))⟩

/-- Finite constraints can be combined with eventually_all. There is no
claim that one functional strictly separates an infinite list. -/
theorem Pointed.separators (h : X.Pointed P) :
    ∃ L : Finset State → Axis, ∀ v, X.WordCone v → P v = 0 → v ≠ 0 →
      ∀ᶠ s in atTop, 0 < L s v := by
  classical
  choose L hL using h.separate
  refine ⟨L,?_⟩
  intro v hv hp hn
  filter_upwards [eventually_ge_atTop ({v} : Finset State)] with s hs
  exact hL s v (Finset.singleton_subset_iff.mp hs) hv hp hn

end System

def Sided (L : Axis) (n : ℕ) (v : State) := 0 < L v ∧ 0 < L ((-1:ℝ)^n • v)

namespace Sided
variable {L : Axis} {n : ℕ} {v : State}

lemma even (h : Sided L n v) : Even n := by
  rcases Nat.even_or_odd n with he|ho
  · exact he
  · have h' := h.2
    simp [ho.neg_one_pow] at h'
    exact (h.1.asymm h').elim

lemma of_even (he : Even n) (hp : 0 < L v) : Sided L n v :=
  ⟨hp, by simpa only [he.neg_one_pow,one_smul] using hp⟩

lemma smul (h : Sided L n v) {c : ℝ} (hc : 0 < c) : Sided L n (c • v) :=
  of_even h.even (by rw [map_smul,smul_eq_mul]; exact mul_pos hc h.1)

end Sided
end STLC3
