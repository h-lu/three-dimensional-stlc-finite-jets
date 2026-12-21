/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AlignedStop

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m n : ℕ} {w u v z : Plan m} {I : List (Label m)}

namespace Plan

def shape (w : Plan m) := w.map (fun y => (y.1.1,SignType.sign y.2))

@[simp] lemma shape_append : shape (w ++ v) = w.shape ++ v.shape := by simp [shape]

lemma shape_length (h : w.shape = v.shape) : w.length = v.length := by
  simpa [shape] using congrArg List.length h

lemma shape_letters (h : w.shape = v.shape) : w.letters = v.letters := by
  simpa [shape,List.map_map,letters,Function.comp_def] using congrArg (List.map Prod.fst) h

lemma shape_split (h : w.shape = shape (u ++ v)) :
    ∃ p q : Plan m, w = p ++ q ∧ p.shape = u.shape ∧ q.shape = v.shape := by
  rw [shape_append] at h
  exact List.map_eq_append_iff.mp h

lemma Idle.of_shape (h : u.Idle) (he : w.shape = u.shape) : w.Idle := by
  intro y hy
  have hh : (y.1.1,SignType.sign y.2) ∈ u.shape := he ▸ List.mem_map_of_mem hy
  obtain ⟨a,ha,hs⟩ := List.mem_map.mp hh
  have he' : SignType.sign a.2 = SignType.sign y.2 := (Prod.mk.inj hs).2
  exact sign_eq_zero_iff.mp (he'.symm.trans (sign_eq_zero_iff.mpr (h _ ha)))

lemma Covered.of_shape (h : u.Covered I) (he : w.shape = u.shape) : w.Covered I := by
  obtain ⟨p,q,rfl,hq,hcov⟩ := h
  obtain ⟨x,y,rfl,_,hy⟩ := shape_split he
  exact ⟨x,y,rfl,hq.of_shape hy,by rw [shape_letters hy]; exact hcov⟩

end Plan

open Plan

lemma Positions.Stopped.of_shape (h : Positions.Stopped n I u) (he : w.shape = u.shape) :
    Positions.Stopped n I w := by
  refine ⟨(shape_letters he).trans h.labels,h.distinct,h.size,?_⟩
  intro L i R hL
  obtain ⟨p,q,r,ρ,t,hu,hp,hq,hr,hc,ht⟩ := h.mark L i R hL
  rw [hu] at he
  obtain ⟨x,r',rfl,hx,hr'⟩ := shape_split he
  obtain ⟨p',y,rfl,hp',hy⟩ := shape_split hx
  obtain ⟨q',z,rfl,hq',hz⟩ := shape_split hy
  obtain ⟨⟨⟨i',ρ'⟩,t'⟩,rfl,hz'⟩ := List.map_eq_singleton_iff.mp hz
  have hh : i' = i ∧ SignType.sign t' = SignType.sign t := Prod.mk.inj hz'
  rw [hh.1]
  exact ⟨p',q',r',ρ',t',rfl,(shape_letters hp').trans hp,(shape_letters hq').trans hq,
    (shape_letters hr').trans hr,hc.of_shape hq',sign_eq_one_iff.mp (hh.2.trans
      (sign_eq_one_iff.mpr ht))⟩

namespace Times

lemma shape_plan {i : Fin n → Label m} {p q t r : Times n}
    (h : ∀ k, SignType.sign (t k) = SignType.sign (r k)) :
    (plan i p t).shape = (plan i q r).shape := by
  simp only [plan,shape,List.map_ofFn,Function.comp_def,h]

open Sturm

lemma shape_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n → Label m) (ρ : E → Times n) {t : E → Times n} (ht : AnalyticAt ℝ t 0)
    {P : Plan m → Prop} (h : ∀ w u, shape w = shape u → P w → P u) :
    FiniteTest (fun z => P (plan i (ρ z) (t z))) := by
  intro a
  choose σ hσ using fun k => tests_stable a (fun z => t z k)
    (((ContinuousLinearMap.proj k : Times n →L[ℝ] ℝ).analyticAt _).comp ht)
  let Q := ∃ z, (∀ k, SignType.sign (t z k) = σ k) ∧ P (plan i (ρ z) (t z))
  refine ⟨Q,?_⟩
  filter_upwards [(eventually_all.mpr hσ).filter_mono inf_le_left] with z hz
  refine propext ⟨fun hp => ⟨z,hz,hp⟩,?_⟩
  rintro ⟨y,hy,hp⟩
  exact h _ _ (shape_plan fun k => (hy k).trans (hz k).symm) hp

end Times
end STLC3
