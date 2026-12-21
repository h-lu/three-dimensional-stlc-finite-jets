/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainTimes
public import STLC3.ThresholdMap
public import STLC3.PositionGraph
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

lemma clip_id (hx : x ∈ Icc a b) : clip a b x = x := by
  rw [clip,min_eq_right hx.2,max_eq_right hx.1]

lemma clip_lip (a b x y : ℝ) : |clip a b x - clip a b y| ≤ |x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,id,clip,max_comm a,min_comm b] using
    ((LipschitzWith.id.min_const b).max_const a).dist_le_mul x y

lemma clip_func {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b x : E → ℝ} (ha : Func a) (hb : Func b) (hx : Func x) :
    Func (fun z => clip (a z) (b z) (x z)) :=
  System.Study.func_max ha (System.Study.func_min hb hx)

def Entry (k : Kernel) (t a b : ℝ) (f : ℝ → ℝ) (x v : ℝ) :=
  v ∈ Icc a b ∧ (v < b ∨ ∀ r s, f r = f s) ∧ Down (row k t v) x (f v)

structure Passage (k : Kernel) (t x p v c d : ℝ) : Prop where
  less : c < v
  below : ∀ z ∈ uIcc x p, row k t v z < d
  path : ∃ y, Down (row k t v) x y ∧
    ∀ z ∈ uIcc y p, z ≠ p → ∃ w ∈ Icc c v, deriv (row k t w) z = 0

lemma Passage.sign (h : Passage k t x p v c d) (hz : z ∈ Ioo p x) :
    ∃ w ∈ Icc c v, 0 ≤ deriv (row k t w) z := by
  obtain ⟨y,hy,hc⟩ := h.path
  rcases lt_or_ge y z with h₁|h₁
  · rcases hy with ⟨_,hh⟩|⟨hh,_⟩
    · exact ⟨v,⟨h.less.le,le_rfl⟩,hh z ⟨h₁,hz.2⟩⟩
    exact (hz.2.not_ge (hh.trans h₁.le)).elim
  obtain ⟨w,hw,he⟩ := hc z (mem_uIcc_of_ge hz.1.le h₁) hz.1.ne'
  exact ⟨w,hw,he.ge⟩

lemma Graph.between (_G : Graph k t l u C a b f) (hv : v ∈ Icc a b)
    (hc : c ≤ v) : clip a b c ∈ Icc c v := by
  rw [clip,min_eq_right (hc.trans hv.2)]
  exact ⟨le_max_right _ _,max_le hv.1 hc⟩

lemma Graph.lift (G : Graph k t l u C a b f) (hv : v ∈ Icc a b)
    (hc : c ≤ v) (hz : z ∈ uIcc (f v) (f (clip a b c))) :
    ∃ w ∈ Icc (clip a b c) v, f w = z := by
  have hw := clip_mem G.width.le c
  have hh := G.continuous.mono (Icc_subset_Icc hw.1 hv.2)
  rw [uIcc_comm] at hz
  exact (show uIcc (f (clip a b c)) (f v) ⊆ f '' Icc (clip a b c) v by
    have he := uIcc_of_le (G.between hv hc).2
    simpa only [he] using! intermediate_value_uIcc (f := f)
      (a := clip a b c) (b := v) (by rwa [he])) hz

lemma Graph.cover (G : Graph k t l u C a b f)
    (he : Entry k t a b f x v) (hc : c ≤ v)
    (hz : z ∈ uIcc (f v) (f (clip a b c))) (hn : z ≠ f (clip a b c)) :
    ∃ w ∈ Icc c v, deriv (row k t w) z = 0 := by
  obtain ⟨w,hw,rfl⟩ := G.lift he.1 hc hz
  have h₁ : clip a b c < w := hw.1.lt_of_ne (fun h => hn (congrArg f h.symm))
  rcases G.critical with h|h
  · have hb := he.2.1.resolve_right (fun h => hn (h _ _))
    exact ⟨w,⟨(G.between he.1 hc).1.trans hw.1,hw.2⟩,
      h w ⟨(clip_mem G.width.le c).1.trans_lt h₁,hw.2.trans_lt hb⟩⟩
  exact (hn (h _ _)).elim


lemma Graph.strict (G : Graph k t l u C a b f)
    (R : Range k t l u C M) (hv : v ∈ Icc a b)
    (hc : c < v) (hd : v-c ≤ 2*(d-value k t f v))
    (hz : z ∈ uIcc (f v) (f (clip a b c))) : row k t v z < d := by
  obtain ⟨w,hw,rfl⟩ := G.lift hv hc.le hz
  have hh := G.between hv hc.le
  have hw' : w ∈ Icc a b := ⟨(clip_mem G.width.le c).1.trans hw.1,hw.2.trans hv.2⟩
  have h₁ := R.lip _ (G.domain hv) _ (G.domain hw') _ (G.map w hw')
  have h₂ := G.lip v hv w hw'
  rw [abs_of_nonneg (sub_nonneg.mpr hw.2)] at h₁ h₂
  have h₃ := (le_abs_self _).trans h₁
  have h₄ := (neg_le_abs _).trans h₂
  unfold value at hd h₄
  linarith only [h₃,h₄,hd,hc,hh.1,hw.1]

lemma Graph.passage (G : Graph k t l u C a b f) (R : Range k t l u C M)
    (hx : x ∈ Icc l u) (he : Entry k t a b f x v)
    (hp : row k t v x < d) (hc : c < v) (hd : v-c ≤ 2*(d-value k t f v)) :
    Passage k t x (f (clip a b c)) v c d := by
  refine ⟨hc,fun z hz => ?_,f v,he.2.2,fun _ hz hn => G.cover he hc.le hz hn⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := f v) hz with hz|hz
  · exact (he.2.2.le (fun _ hm => (R.regular _ (G.domain he.1)).diff _
      (uIcc_subset_Icc hx (G.map v he.1) hm)) hz).trans_lt hp
  exact G.strict R he.1 hc hd hz

end Position
end STLC3
