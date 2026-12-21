/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SourcePaths
public import STLC3.SourceMenu
public import STLC3.MotionPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame Tame.Radius RayHeight
variable {m : ℕ} {X : System m} {f g : ℝ → State}
  {d : ℕ} {s r t C K : ℝ} {i j : Label m}

/-- Compact tame source fibres, with actual time bounded by a
constant multiple of their budget and the origin always available
for small positive budgets. -/
structure Supply (X : System m) where
  sets : ℝ → Set State
  sources : X.Sources sets
  initial : Initial sets

namespace Supply
variable {ι : Type} [Finite ι] {D : Supply X}

def Contains (D : Supply X) (f : ℝ → State) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), f s ∈ D.sets t

lemma Contains.congr (h : D.Contains f) (he : f =ᶠ[𝓝[>] 0] g) : D.Contains g := by
  filter_upwards [h] with t ht
  filter_upwards [ht,he] with s hs hh
  exact hh ▸ hs

def zero (X : System m) : Supply X where
  sets _ := {0}
  sources := Sources.origin X
  initial := Eventually.of_forall fun _ => ⟨isCompact_singleton,rfl⟩

def union (D E : Supply X) : Supply X where
  sets t := D.sets t ∪ E.sets t
  sources := D.sources.union E.sources
  initial := D.initial.union E.initial

def pool (P : ι → Supply X) : Supply X where
  sets t := {0} ∪ ⋃ i, (P i).sets t
  sources := by
    apply (Sources.origin X).union
    refine ⟨Fibres.iUnion (fun i => (P i).sources.tame),?_⟩
    choose K hK ht using fun i => (P i).sources.actual
    obtain ⟨B,hB⟩ := Finite.bddAbove_range K
    refine ⟨|B|+1,by positivity,?_⟩
    filter_upwards [eventually_all.mpr ht,self_mem_nhdsWithin] with t he hp
    apply iUnion_subset
    intro i
    have h := (hB (mem_range_self i)).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
    exact (he i).trans (X.reachable_mono (mul_le_mul_of_nonneg_right h (le_of_lt hp)))
  initial := by
    filter_upwards [eventually_all.mpr fun i => (P i).initial] with t ht
    exact ⟨isCompact_singleton.union (isCompact_iUnion (fun i => (ht i).1)),Or.inl rfl⟩

lemma in_pool (P : ι → Supply X) (i : ι) (t : ℝ) : (P i).sets t ⊆ (pool P).sets t :=
  fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩)

lemma pool_contains (P : ι → Supply X) (i : ι) (h : (P i).Contains f) :
    (pool P).Contains f := by
  filter_upwards [h] with t ht
  exact ht.mono fun _ h => in_pool P i t h

lemma small (D : Supply X) {P : State → Prop} (hp : ∀ᶠ x in 𝓝 (0:State), P x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.sets t, P x := by
  obtain ⟨C,hC,he⟩ := (D.sources.front 0 0).budget
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp hp
  filter_upwards [he,Ioo_mem_nhdsGT (div_pos hr hC)] with t ht hh' x hx
  apply hh
  rw [mem_ball,dist_zero_right]
  exact (ht x hx).1.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hh'.2)

end Supply
end System
end STLC3
