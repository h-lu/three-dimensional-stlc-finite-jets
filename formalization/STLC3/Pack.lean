/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameNeighborhood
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

variable {m : ℕ} {X : System m} {M N : Move}
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A compact family of signed analytic endpoint maps. Durations
are normalized by one common small budget. -/
structure Pack (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  box : Set E
  compact : IsCompact box
  tame : Rel (· ∈ box)
  eval : (ℝ × E) × State → State
  analytic : ∀ p ∈ box, AnalyticAt ℝ eval ((0,p),0)
  base : ∀ p ∈ box, ∀ᶠ x in 𝓝 (0:State), eval ((0,p),x) = x

namespace Pack
variable {P : Pack E} {D : Pack H}

lemma zero (P : Pack E) {p} (hp : p ∈ P.box) : P.eval ((0,p),0) = 0 :=
  (P.base p hp).self_of_nhds

def Uses (P : Pack E) (M : Move) :=
  ∀ᶠ z : ℝ × State in 𝓝 0, 0 ≤ z.1 → ∀ p ∈ P.box, M (z.1,z.2,P.eval ((z.1,p),z.2))

lemma near (P : Pack E) {p} (hp : p ∈ P.box) :
    Tendsto (fun z : (ℝ × State) × E => P.eval ((z.1.1,z.2),z.1.2))
      (𝓝 (0,p)) (𝓝 0) := by
  have ht := (P.analytic p hp).continuousAt.tendsto
  rw [P.zero hp] at ht
  have hu : Tendsto (fun z : (ℝ × State) × E => ((z.1.1,z.2),z.1.2))
      (𝓝 (0,p)) (𝓝 ((0,p),0)) :=
    (show ContinuousAt (fun z : (ℝ × State) × E => ((z.1.1,z.2),z.1.2)) (0,p) by fun_prop)
  exact ht.comp hu

lemma small (P : Pack E) {R : State → Prop} (h : ∀ᶠ x in 𝓝 0, R x) :
    ∀ᶠ z : ℝ × State in 𝓝 0, ∀ p ∈ P.box, R (P.eval ((z.1,p),z.2)) := by
  apply tube (P := fun z : (ℝ × State) × E => R (P.eval ((z.1.1,z.2),z.1.2))) P.compact
  intro p hp
  exact (P.near hp).eventually h

def seq (P : Pack E) (D : Pack H) : Pack (E × H) where
  box := P.box ×ˢ D.box
  compact := P.compact.prod D.compact
  tame := (P.tame.comp Func.fst).and (D.tame.comp Func.snd)
  eval := fun z => D.eval ((z.1.1,z.1.2.2),P.eval ((z.1.1,z.1.2.1),z.2))
  analytic := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    let a : (ℝ × (E × H)) × State := ((0,p,q),0)
    have ht := (analytic_fst _).comp (analytic_fst a)
    have he := (analytic_snd _).comp (analytic_fst a)
    have h₁ := (ht.prod ((analytic_fst _).comp he)).prod (analytic_snd a)
    have h₂ := ht.prod ((analytic_snd _).comp he)
    have h₃ := (P.analytic p hp).comp_of_eq h₁ rfl
    exact (D.analytic q hq).comp_of_eq (h₂.prod h₃) (Prod.ext rfl (P.zero hp))
  base := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    filter_upwards [P.base p hp,D.base q hq] with x hp hq
    rwa [hp]

lemma Uses.seq (h : P.Uses M) (h' : D.Uses N) : (P.seq D).Uses (M.seq N) := by
  have hn : ∀ᶠ z : ℝ × State in 𝓝 0, ∀ p ∈ P.box,
      0 ≤ z.1 → ∀ q ∈ D.box, N (z.1,P.eval ((z.1,p),z.2),
        D.eval ((z.1,q),P.eval ((z.1,p),z.2))) := by
    apply tube (P := fun z : (ℝ × State) × E => 0 ≤ z.1.1 → ∀ q ∈ D.box,
      N (z.1.1,P.eval ((z.1.1,z.2),z.1.2),D.eval ((z.1.1,q),P.eval ((z.1.1,z.2),z.1.2))))
      P.compact
    intro p hp
    have ht : Tendsto (fun z : (ℝ × State) × E => z.1.1) (𝓝 (0,p)) (𝓝 0) :=
      continuousAt_fst.fst
    exact (ht.prodMk_nhds (P.near hp)).eventually h'
  filter_upwards [h,hn] with z hz he hu p hp
  exact ⟨_,hz hu _ hp.1,he _ hp.1 hu _ hp.2⟩

end Pack
end System
end STLC3
