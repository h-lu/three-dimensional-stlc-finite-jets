/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AlignedInward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}


structure Pattern.Bounded (P : Pattern C) (L : ℕ) (Δ : Finset ℝ) : Prop where
  common : ∀ i, pressureBound P.a P.b (V.height i) ≤ L
  individual : ∀ i (J : Individual C i), pressureBound J.a J.b (V.height i) ≤ L
  rates : P.rates ⊆ Δ
  extra : ∀ i (J : Individual C i), (J.a:ℝ)+V.height i ∈ Δ

def Fan.Bounded (H : Fan F X) (L : ℕ) (Δ : Finset ℝ) :=
  ∀ (V : View H) (C : Lens V) (P : Pattern C), P.Bounded L Δ

lemma Fan.bounds (H : Fan F X) : ∃ L Δ, H.Bounded L Δ := by
  classical
  have h : ∀ᶠ u in atTop (α := ℕ × Finset ℝ), H.Bounded u.1 u.2 := by
    refine eventually_all.mpr fun V => eventually_all.mpr fun C => eventually_all.mpr fun P => ?_
    have hh : ∀ᶠ u in atTop (α := ℕ × Finset ℝ), ∀ i, pressureBound P.a P.b (V.height i) ≤ u.1 :=
      eventually_all.mpr fun i => (eventually_ge_atTop
        (pressureBound P.a P.b (V.height i),(∅:Finset ℝ))).mono fun _ hu => hu.1
    have ht : ∀ᶠ u in atTop (α := ℕ × Finset ℝ), ∀ i (J : Individual C i),
        pressureBound J.a J.b (V.height i) ≤ u.1 ∧ (J.a:ℝ)+V.height i ∈ u.2 :=
      eventually_all.mpr fun i => eventually_all.mpr fun J =>
        (eventually_ge_atTop (pressureBound J.a J.b (V.height i),({(J.a:ℝ)+V.height i}:Finset ℝ))).mono
          fun _ hu => ⟨hu.1,hu.2 (Finset.mem_singleton_self _)⟩
    filter_upwards [hh,ht,eventually_ge_atTop ((0:ℕ),P.rates)] with u hh' ht' hu
    exact ⟨hh',fun i J => (ht' i J).1,hu.2,fun i J => (ht' i J).2⟩
  obtain ⟨u,hu⟩ := h.exists
  exact ⟨_,_,hu⟩

lemma Pattern.Bounded.height {L : ℕ} {Δ : Finset ℝ} (h : P.Bounded L Δ) (i : Label m) :
    V.height i ≤ L := by
  have he := h.common i
  unfold pressureBound at he
  omega

lemma Pattern.Bounded.power {L : ℕ} {Δ : Finset ℝ} (h : P.Bounded L Δ) :
    P.a.natAbs ≤ L := by
  have he := h.common V.ref.val
  unfold pressureBound at he
  omega

end FastSector

end STLC3
