/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Position
open Tame Tame.Radius Singular RayHeight
variable {l u a b x y z t v w C M : ℝ} {f g h : ℝ → ℝ}

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

variable {α β : ℝ → ℝ}

open System.Cut
variable {c d r s p q : ℝ}

lemma finite_between (hf : FiniteGerm f) (hg : FiniteGerm g) (hh : one.known h)
    (hm : ∀ᶠ s in 𝓝[>] (0:ℝ), h s ∈ Icc (f s) (g s)) : FiniteGerm h := by
  obtain ⟨x,hx⟩ := hf.finite
  obtain ⟨y,hy⟩ := hg.finite
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), h t ∈ Icc (x-1) (y+1) := by
    filter_upwards [hx.eventually_const_le (sub_one_lt x),
      hy.eventually_le_const (lt_add_one y),hm] with t h₁ h₂ h₃
    exact ⟨h₁.trans h₃.1,h₃.2.trans h₂⟩
  obtain ⟨b,_,ht⟩ := one_limit (one.tuple_scalar hh) isCompact_Icc hs
  exact ⟨hh,b,ht⟩

structure Chart (k : Kernel) (L U : ℝ → ℝ) (C : ℝ) (α β : ℝ → ℝ)
    (χ : ℝ × ℝ → ℝ) : Prop where
  left : Func α
  right : Func β
  tame : Func χ
  graph : ∀ᶠ t in 𝓝[>] (0:ℝ), Graph k t (L t) (U t) C (α t) (β t) (fun v => χ (t,v))

structure Test (k : Kernel) (L U : ℝ → ℝ) (C : ℝ) (A H : ℝ → ℝ) : Prop where
  pos : one.known A
  high : FiniteGerm H
  side : ∀ᶠ t in 𝓝[>] (0:ℝ), A t ∈ Icc (L t) (U t) ∧ H t ∈ Icc (-C) C ∧
    row k t (H t) (A t) < speed H t

def Joins (k : Kernel) (α β : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (A H : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), Entry k t (α t) (β t) (fun v => χ (t,v)) (A t) (H t)

def Eligible (L U B : ℝ → ℝ) :=
  FiniteGerm B ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), B t ∈ Icc (L t) (U t)

def Wins (k : Kernel) (A H B : ℝ → ℝ) :=
  ∃ h z, FiniteGerm h ∧ FiniteGerm z ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), Passage k t (A t) (B t) (H t) (h t) (speed H t) ∧
      z t ∈ Icc (h t) (H t) ∧ HasDerivAt (height h) (row k t (z t) (B t)) t

def cutHeight (α β : ℝ → ℝ) (p : ℝ × ℝ) := clip (α p.1) (β p.1) p.2

def field (k : Kernel) (α β : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  value k p.1 (fun v => χ (p.1,v)) (cutHeight α β p)

namespace Chart
variable (D : Chart k L U C α β χ) (S : Strip k L U C M)

include D in
lemma cut : Func (cutHeight α β) := clip_func (D.left.comp Func.fst) (D.right.comp Func.fst) Func.snd

include D S in
lemma bound : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v, |field k α β χ (t,v)| ≤ M := by
  filter_upwards [D.graph,S.valid] with t G R v
  have hv := clip_mem G.width.le v
  exact R.bound _ (G.domain hv) _ (G.map _ hv)

include D S in
lemma law : Law (field k α β χ) := by
  refine ⟨S.tame.comp ((Func.fst.prod D.cut).prod (D.tame.comp (Func.fst.prod D.cut))),
    ⟨M,D.bound S⟩,?_⟩
  filter_upwards [D.graph] with t G v w
  exact (G.lip _ (clip_mem G.width.le v) _ (clip_mem G.width.le w)).trans (by
    linarith [clip_lip (α t) (β t) v w,abs_nonneg (v-w)])

include D S in
lemma solution :
    ∃ h z B, FiniteGerm h ∧ FiniteGerm z ∧ Eligible L U B ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), defect (field k α β χ) h t = 0 ∧
        z t = clip (α t) (β t) (h t) ∧ B t = χ (t,z t) ∧
        HasDerivAt (height h) (row k t (z t) (B t)) t := by
  obtain ⟨h,hh,_,he⟩ := (D.law S).solve (D.bound S)
  let z := fun t => cutHeight α β (t,h t)
  let B := fun t => χ (t,z t)
  have hz : one.known z := (D.cut one (regular.point.prod (one.tuple_scalar hh.known))).scalar
  have hb : one.known B := (D.tame one (regular.point.prod (one.tuple_scalar hz))).scalar
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ Icc (-C) C ∧ B t ∈ Icc (L t) (U t) := by
    filter_upwards [D.graph] with t G
    have hv := clip_mem G.width.le (h t)
    exact ⟨G.domain hv,G.map _ hv⟩
  have hp := hm.mono fun _ h => h.2
  refine ⟨h,z,B,hh,finite_between (FiniteGerm.const _) (FiniteGerm.const _) hz
    (hm.mono fun _ h => h.1),⟨finite_between S.left S.right hb hp,hp⟩,?_⟩
  exact he.mono fun _ h => ⟨h.1,rfl,rfl,h.2.2.1⟩


include D S in
theorem choose :
    ∃ B, Eligible L U B ∧ ∀ A H, Test k L U C A H → Joins k α β χ A H → Wins k A H B := by
  obtain ⟨h,z,B,hh,hz,hB,he⟩ := D.solution S
  refine ⟨B,hB,fun A H T J => ⟨h,z,hh,hz,?_⟩⟩
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), field k α β χ (t,H t) =
      value k t (fun s => χ (t,s)) (H t) := by
    filter_upwards [J] with t ht
    exact congrArg (value k t (fun s => χ (t,s))) (clip_id ht.1)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), field k α β χ (t,H t) < speed H t := by
    filter_upwards [D.graph,S.valid,hv,T.side,J] with t G R h₀ ht hj
    rw [h₀]
    exact (hj.2.2.le (fun _ hm => (R.regular _ ht.2.1).diff _
      (uIcc_subset_Icc ht.1 (G.map _ hj.1) hm)) right_mem_uIcc).trans_lt ht.2.2
  have hc := (D.law S).chase T.high hh hp (he.mono fun _ h => h.1)
  filter_upwards [D.graph,S.valid,hv,T.side,J,hc,he] with t G R h₀ ht hj hc he
  have hd := hc.2
  rw [h₀] at hd
  refine ⟨?_,?_,he.2.2.2⟩
  · rw [he.2.2.1,he.2.1]
    exact G.passage R ht.1 hj ht.2.2 hc.1 hd
  rw [he.2.1]
  exact G.between hj.1 hc.1.le

end Chart
end Position
end STLC3
