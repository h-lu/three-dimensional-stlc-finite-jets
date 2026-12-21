/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PullBase
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {u : Ultrafilter (α × ℝ)}

lemma Base.min {a b : α → ℝ} (K : Base l) (ha : K.known a) (hb : K.known b) :
    K.known (fun x => min (a x) (b x)) := by
  rcases K.dichotomy ha hb with h|h
  · exact K.congr ha (h.mono fun _ hx => (min_eq_left hx).symm)
  exact K.congr hb (h.mono fun _ hx => (min_eq_right hx.le).symm)

/-- The ultrafilter specifies an order cut separated from all base points. -/
structure OpenCut (K : Base l) (u : Ultrafilter (α × ℝ)) : Prop where
  fst : Tendsto (Prod.fst : α × ℝ → α) (u : Filter (α × ℝ)) l
  bound : ∀ᶠ z : α × ℝ in u, z.2 ∈ Ioo (-1:ℝ) 1
  ne : ∀ ⦃a⦄, K.known a → ∀ᶠ z : α × ℝ in u, z.2 ≠ a z.1

namespace OpenCut

variable (h : OpenCut K u)

def boxes (h : OpenCut K u) : Filter (α × ℝ) where
  sets := {s | ∃ a b, K.known a ∧ K.known b ∧ (∀ᶠ z : α × ℝ in u, z.2 ∈ Ioo (a z.1) (b z.1)) ∧
    ∀ᶠ x in l, ∀ y ∈ Ioo (a x) (b x), (x,y) ∈ s}
  univ_sets := ⟨_,_,K.const _,K.const _,h.bound,Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨a,b,ha,hb,hu,hs⟩ hst
    exact ⟨a,b,ha,hb,hu,hs.mono fun x hx y hy => hst (hx y hy)⟩
  inter_sets := by
    rintro s t ⟨a,b,ha,hb,hu,hs⟩ ⟨c,d,hc,hd,hv,ht⟩
    refine ⟨_,_,K.max ha hc,K.min hb hd,?_,?_⟩
    · filter_upwards [hu,hv] with z hz hw
      exact ⟨max_lt hz.1 hw.1,lt_min hz.2 hw.2⟩
    filter_upwards [hs,ht] with x hx hw y hy
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy.1
    obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hy.2
    exact ⟨hx y ⟨h₁,h₃⟩, hw y ⟨h₂,h₄⟩⟩

lemma le : (u : Filter (α × ℝ)) ≤ h.boxes := by
  rintro s ⟨a,b,ha,hb,hu,hs⟩
  exact (hu.and (h.fst.eventually hs)).mono fun z hz => hz.2 z.2 hz.1

instance proper : NeBot h.boxes := neBot_of_le h.le

lemma proj : Tendsto Prod.fst h.boxes l := by
  intro s hs
  exact ⟨_,_,K.const _,K.const _,h.bound,show ∀ᶠ x in l,
    ∀ y ∈ Ioo (-1:ℝ) 1, (x,y) ∈ Prod.fst ⁻¹' s from
      (show ∀ᶠ x in l, x ∈ s from hs).mono fun _ hx _ _ => hx⟩

lemma choose {P : α × ℝ → Prop} (hp : ∀ᶠ z in h.boxes, P z) :
    ∃ c, K.known c ∧ ∀ᶠ x in l, P (x,c x) := by
  obtain ⟨a,b,ha,hb,hu,hs⟩ := hp
  have he : ∀ᶠ x in l, a x < b x :=
    K.transfer_lt (L := map (Prod.fst : α × ℝ → α) (u : Filter (α × ℝ))) h.fst ha hb (hu.mono fun _ hx => hx.1.trans hx.2)
  refine ⟨_,K.div (K.add ha hb) (K.const 2),?_⟩
  filter_upwards [hs,he] with x hx hy
  exact hx _ ⟨by linarith,by linarith⟩

lemma cut : StrictCut (K.pull h.proj) (Prod.snd : α × ℝ → ℝ) := by
  rintro f ⟨a,ha,he⟩
  rcases Ultrafilter.eventually_or.mp ((h.ne ha).mono fun _ hx => hx.lt_or_gt) with hu|hu
  · left
    have hh : ∀ᶠ z in h.boxes, z.2 < a z.1 :=
      ⟨_,_,K.const (-1),ha,(h.bound.and hu).mono fun _ hx => ⟨hx.1.1,hx.2⟩,
        Eventually.of_forall fun _ _ hy => hy.2⟩
    exact (hh.and he).mono fun _ hx => hx.1.trans_eq hx.2
  right
  have hh : ∀ᶠ z in h.boxes, a z.1 < z.2 :=
    ⟨_,_,ha,K.const 1,(h.bound.and hu).mono fun _ hx => ⟨hx.2,hx.1.2⟩,
      Eventually.of_forall fun _ _ hy => hy.1⟩
  exact (hh.and he).mono fun _ hx => hx.2.symm.trans_lt hx.1

end OpenCut
end Tame
end STLC3
