/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius
variable {χ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {t l u x y : ℝ}

def lowerValue (χ : ℝ × ℝ → ℝ) (a : ℝ → ℝ) :=
  edgeValue (fun p => χ (p.1,a p.1+p.2))

def upperValue (χ : ℝ × ℝ → ℝ) (b : ℝ → ℝ) :=
  edgeValue (fun p => χ (p.1,b p.1-p.2))

def fill (χ : ℝ × ℝ → ℝ) (a b : ℝ → ℝ) (p : ℝ × ℝ) :=
  if p.2 ≤ a p.1 then lowerValue χ a p.1
  else if b p.1 ≤ p.2 then upperValue χ b p.1 else χ p

lemma Func.fill (h : Func χ) (ha : Func a) (hb : Func b) : Func (Tame.fill χ a b) := by
  have A := ha.comp (Func.fst (F := ℝ))
  have B := hb.comp (Func.fst (F := ℝ))
  exact Func.ite (Func.snd.le A)
    ((h.comp (Func.fst.prod (A.add Func.snd))).edgeValue.comp Func.fst)
    (Func.ite (B.le Func.snd) ((h.comp (Func.fst.prod (B.sub Func.snd))).edgeValue.comp Func.fst) h)

lemma fill_open (χ : ℝ × ℝ → ℝ) (hx : x ∈ Ioo (a t) (b t)) :
    Tame.fill χ a b (t,x) = χ (t,x) := by simp [fill,hx.1.not_ge,hx.2.not_ge]

lemma fill_local (χ : ℝ × ℝ → ℝ) (hx : x ∈ Ioo (a t) (b t)) :
    (fun v => Tame.fill χ a b (t,v)) =ᶠ[𝓝 x] (fun v => χ (t,v)) :=
  (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hx)).mono fun _ hv => fill_open _ hv

lemma Func.lower_edge (h : Func χ) (ha : Func a) (hab : a t < b t)
    (hm : ∀ y ∈ Ioo (a t) (b t), χ (t,y) ∈ Icc l u) :
    Tame.fill χ a b (t,a t) ∈ Icc l u ∧ ContinuousWithinAt (fun y => Tame.fill χ a b (t,y)) (Ioi (a t)) (a t) := by
  have hf := h.comp (Func.fst.prod ((ha.comp (Func.fst (F := ℝ))).add Func.snd))
  obtain ⟨hv,ht⟩ := hf.edge (l := l) (u := u) t (by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with r hr
    exact hm _ ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  have he : Tendsto (fun y => y-a t) (𝓝[>] (a t)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := a t) (s := Ioi (a t)))).sub_const (a t),
      eventually_mem_nhdsWithin.mono fun _ h => sub_pos.mpr h⟩
  have hh : Tame.fill χ a b (t,a t) = lowerValue χ a t := ite_eq_left le_rfl
  refine ⟨hh.symm ▸ hv,?_⟩
  rw [ContinuousWithinAt,hh]
  refine (ht.comp he).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with y hy
  simp only [Function.comp_apply,add_sub_cancel,fill_open _ hy]

lemma Func.upper_edge (h : Func χ) (hb : Func b) (hab : a t < b t)
    (hm : ∀ y ∈ Ioo (a t) (b t), χ (t,y) ∈ Icc l u) :
    Tame.fill χ a b (t,b t) ∈ Icc l u ∧ ContinuousWithinAt (fun y => Tame.fill χ a b (t,y)) (Iio (b t)) (b t) := by
  have hf := h.comp (Func.fst.prod ((hb.comp (Func.fst (F := ℝ))).sub Func.snd))
  obtain ⟨hv,ht⟩ := hf.edge (l := l) (u := u) t (by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with r hr
    exact hm _ ⟨by linarith [hr.2],by linarith [hr.1]⟩)
  have he : Tendsto (fun y => b t-y) (𝓝[<] (b t)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := b t) (s := Iio (b t)))).const_sub (b t),
      eventually_mem_nhdsWithin.mono fun _ h => sub_pos.mpr h⟩
  have hh : Tame.fill χ a b (t,b t) = upperValue χ b t := by simp [Tame.fill,hab.not_ge]
  refine ⟨hh.symm ▸ hv,?_⟩
  rw [ContinuousWithinAt,hh]
  refine (ht.comp he).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with y hy
  simp only [Function.comp_apply,sub_sub_cancel,fill_open _ hy]


lemma close_interval (h : Func χ) (ha : Func a) (hb : Func b) (hab : a t < b t)
    (hm : ∀ y ∈ Ioo (a t) (b t), χ (t,y) ∈ Icc l u)
    (hc : ∀ y ∈ Ioo (a t) (b t), ContinuousAt (fun v => χ (t,v)) y) :
    (∀ y ∈ Icc (a t) (b t), fill χ a b (t,y) ∈ Icc l u) ∧
    ContinuousOn (fun v => fill χ a b (t,v)) (Icc (a t) (b t)) := by
  have hl := h.lower_edge ha hab hm
  have hu := h.upper_edge hb hab hm
  constructor <;> intro v hv
  · rcases hv.1.eq_or_lt with h₁|h₁
    · exact h₁ ▸ hl.1
    rcases hv.2.eq_or_lt with h₂|h₂
    · exact h₂.symm ▸ hu.1
    rw [fill_open χ ⟨h₁,h₂⟩]
    exact hm _ ⟨h₁,h₂⟩
  rcases hv.1.eq_or_lt with h₁|h₁
  · rw [← h₁]
    exact (continuousWithinAt_Ioi_iff_Ici.mp hl.2).mono Icc_subset_Ici_self
  rcases hv.2.eq_or_lt with h₂|h₂
  · rw [h₂]
    exact (continuousWithinAt_Iio_iff_Iic.mp hu.2).mono Icc_subset_Iic_self
  exact ((hc v ⟨h₁,h₂⟩).congr (fill_local χ ⟨h₁,h₂⟩).symm).continuousWithinAt

end Tame
end STLC3
