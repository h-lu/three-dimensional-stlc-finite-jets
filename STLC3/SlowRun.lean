/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfilePortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

namespace Profile
open STLC3.System.Cut

variable {f g : ι → E × ℝ → ℝ} {s u : UnitTime} {b' t : ℝ}

namespace Formula

variable {D : Formula E ι} {hv : ∀ i, InCube (v i)} {w : E × ℝ × ℝ}
    {L : Axis} {μ : ℝ} {K : Kit X Z}

open Tame.Radius
variable {τ : ℝ → ℝ} {x' y' : ℝ → State}
    {Q : ℝ → ℝ → State} {w' : ℝ → E × ℝ × ℝ}

structure SlowRun (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m)
    (τ : ℝ → ℝ) (x y : ℝ → State) (Q : ℝ → ℝ → State) : Prop where
  known : KnownCurve Q
  confined : Confined 1 Q
  continuous : ∀ᶠ r in 𝓝[>] (0:ℝ), ContinuousOn (Q r) UnitTime
  slow : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), SlowPiece (Q r) 0 1 (C*τ r) 0
  portions : ∀ t : ℝ, 0 < t → ∀ᶠ r in 𝓝[>] (0:ℝ), D.Portions hv X t (Q r)
  ends : ∀ᶠ r in 𝓝[>] (0:ℝ), Q r 0 = x r ∧ Q r 1 = y r

lemma slow_run [FiniteDimensional ℝ E] (h : D.Slow X v)
    (ht : one.known τ) (hx : one.Tuple x') (hy : one.Tuple y')
    (hs : Tendsto τ (𝓝[>] 0) (𝓝 0)) (hn : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ τ r)
    (hz : Tendsto x' (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), D.capped.relation hv X (τ r,x' r,y' r)) :
    ∃ Q, D.SlowRun hv X τ x' y' Q := by
  obtain ⟨w,hw,he⟩ := D.capped.select ht hx hy hs hz he
  obtain ⟨Q,hQ,hq⟩ := D.known_curve hv X ht hx hw hs hz (he.mono fun _ h => h.1)
  have ht' := hs.prodMk_nhds hz
  refine ⟨Q,hQ,?_,?_,?_,?_,?_⟩
  · intro δ hδ
    filter_upwards [ht'.eventually (D.small_curve hv X hδ),he,hq] with r hu he hq s h
    rw [Nat.cast_one] at h
    rw [hq _ h]
    exact hu _ he.1 s
  · filter_upwards [hq] with r hq
    exact (Average.extPath_cont _).continuousOn.congr hq
  · obtain ⟨C,hC,hu⟩ := slow h hv
    refine ⟨C,hC,?_⟩
    filter_upwards [ht'.eventually hu,hn,he,hq] with r hu hn he hq s ha u hb
    rw [hq s ha,hq u hb]
    exact hu hn _ he.1 _ ha _ hb
  · intro t ht
    filter_upwards [ht'.eventually (D.portions hv X),hs.eventually_le_const ht,hn,he,hq]
      with r hh hs hn he hq s ha u hb hsu
    rw [hq s ha,hq u hb]
    exact hh _ he.1 t ht ⟨hn,hs⟩ _ ha _ hb hsu
  filter_upwards [ht'.eventually (D.ends hv X),he,hq] with r hh he hq
  rw [hq 0 (left_mem_Icc.mpr zero_le_one),hq 1 (right_mem_Icc.mpr zero_le_one)]
  exact ⟨(hh _ he.1).1,(hh _ he.1).2.trans he.2⟩

namespace SlowRun
variable (h : D.SlowRun hv X τ x' y' Q)
include h

lemma reverse : D.SlowRun hv X.opposite τ y' x' (fun r s => Q r (1-s)) := by
  have hu (s : ℝ) (hs : s ∈ UnitTime) : 1-s ∈ UnitTime :=
    ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro β g B e he hB s hs
    exact h.known B he hB (B.sub (B.const 1) hs)
  · intro δ hδ
    filter_upwards [h.confined δ hδ] with r he s hs
    rw [Nat.cast_one] at hs he
    exact he _ (hu _ hs)
  · filter_upwards [h.continuous] with r hr
    exact hr.comp (show Continuous (fun s : ℝ => 1-s) by fun_prop).continuousOn fun s => hu s
  · obtain ⟨C,hC,hc⟩ := h.slow
    exact ⟨C,hC,hc.mono fun _ hh s hs u hu' => hh _ (hu _ hs) _ (hu _ hu')⟩
  · intro t ht
    filter_upwards [h.portions t ht] with r he s hs u hu' hsu
    obtain ⟨h₁,h₂⟩ := he _ (hu _ hu') _ (hu _ hs) (sub_le_sub_left hsu _)
    rw [opposite_opposite]
    exact ⟨h₂,h₁⟩
  filter_upwards [h.ends] with r he
  simp only [sub_zero,sub_self]
  exact he.symm

lemma connect (hk : D.freed.Ready hv K μ) (L : Axis) :
    Connect X L Z μ K.plus K.minus K.pack 1 τ x' y' := by
  refine ⟨Q,⟨h.known,h.confined,by simpa only [Nat.cast_one] using h.continuous,?_,?_⟩,
    by simpa only [Nat.cast_one] using h.ends⟩
  · filter_upwards [hk,self_mem_nhdsWithin] with t hk ht
    obtain ⟨δ,hδ,hk⟩ := hk
    filter_upwards [h.portions _ ht,h.confined δ hδ] with r he hc j hj s hs u hu
    have hj : j = 0 := by omega
    subst j
    simp only [Nat.cast_zero,zero_add,Nat.cast_one] at hs hu hc
    have hu' : u ∈ UnitTime := ⟨hs.1.trans hu.1,hu.2⟩
    obtain ⟨h₁,h₂⟩ := he _ hs _ hu' hu.1
    exact hk _ _ (hc _ hs) (hc _ hu') h₁ h₂
  obtain ⟨C,hC,hc⟩ := h.slow
  refine ⟨C,hC,fun j hj => .inl ?_⟩
  have hj : j = 0 := by omega
  subst j
  simpa only [Nat.cast_zero,zero_add] using hc

end SlowRun

end Formula
end Profile
end Motion
end STLC3
