/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Feasible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame Times
variable {m n : ℕ} {X Y : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m}
    {j : Label m} {l η ε k : ℝ} {t ρ σ : Times n} {s : State × ℝ}
    {x : Plane} {L : Plane →L[ℝ] ℝ} {P : Depot X} {Q : Depot Y}
namespace Depot

def bid (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m) (q : Query n) :=
  sInf (amount F X b i q '' P.allowed i)

def Winner (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m)
    (q : Query n) (o : Choice n) :=
  o ∈ P.allowed i ∧ amount F X b i q o = P.bid F b i q

def Gradient (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m)
    (q : Query n) (L : Plane →L[ℝ] ℝ) :=
  HasFDerivAt (fun y => P.bid F b i (q.1,q.2.1,y)) L q.2.2

theorem bid_func (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m) :
    Func (P.bid F b i) := by
  obtain ⟨g,hg,he⟩ := P.cost_model F b i
  have hh : Rel (fun z : Query n × ℝ => z.2 ∈ amount F X b i z.1 '' P.allowed i) := by
    have hu := Func.fst (E := Query n × ℝ) (F := Choice n)
    apply (((P.allowed_rel i).comp Func.snd).and
      ((hg.comp ((Func.fst.comp hu).prod Func.snd)).eq (Func.snd.comp hu))).ex.congr
    intro q
    exact exists_congr fun o => and_congr_right fun ho => by rw [he _ _ ho]
  exact hh.inf

theorem winner_rel (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m) :
    Rel (fun z : Query n × Choice n => P.Winner F b i z.1 z.2) := by
  obtain ⟨g,hg,he⟩ := P.cost_model F b i
  apply (((P.allowed_rel i).comp Func.snd).and
    (hg.eq ((P.bid_func F b i).comp Func.fst))).congr
  intro z
  exact and_congr_right fun ho => by rw [he _ _ ho]

theorem gradient_rel (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m) :
    Rel (fun z : Query n × (Plane →L[ℝ] ℝ) => P.Gradient F b i z.1 z.2) := by
  have hu := Func.fst (E := Query n) (F := Plane)
  have hv := Func.fst (E := Query n) (F := Plane →L[ℝ] ℝ)
  have hg := (P.bid_func F b i).comp ((Func.fst.comp hu).prod
    ((Func.fst.comp (Func.snd.comp hu)).prod Func.snd))
  exact hg.hasFDerivAt hv (Func.snd.comp (Func.snd.comp hv)) Func.snd

def assign (P : Depot X) (i : Fin n → Label m) (ρ : Times n) (h : ∀ r, 1 ≤ ρ r) :
    PriceData X := P.price (table i ρ) (table_pos h)

lemma bid_eq (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m)
    (h : ∀ r, 1 ≤ ρ r) (l : ℝ) (x : Plane) :
    P.bid F b i (ρ,l,x) = (P.assign i ρ h).value F b l x := by
  unfold bid PriceData.value
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨⟨s,t⟩,ho,rfl⟩
    obtain ⟨hs,hp,ht⟩ := allowed_iff.mp ho
    exact ⟨_,⟨s,hs,plan i ρ t,Times.layout,positive.mpr hp,
      by rw [Times.time]; exact ht,rfl⟩,rfl⟩
  rintro ⟨_,⟨s,hs,w,hw,hp,ht,rfl⟩,rfl⟩
  obtain ⟨t,rfl⟩ := table_plan (show w.layout = table i ρ from hw)
  rw [Times.time] at ht
  exact ⟨(s,t),allowed_iff.mpr ⟨hs,positive.mp hp,ht⟩,rfl⟩

theorem winner_iff (h : ∀ r, 1 ≤ ρ r) :
    P.Winner F b i (ρ,l,x) (s,t) ↔ (P.assign i ρ h).Optimal F b l x s (plan i ρ t) := by
  rw [Winner,bid_eq P F b i h,allowed_iff]
  constructor
  · rintro ⟨⟨hs,hp,ht⟩,he⟩
    exact ⟨hs,Times.layout,positive.mpr hp,by rw [Times.time]; exact ht,he⟩
  intro hh
  exact ⟨⟨hh.source,positive.mp hh.pos,by rw [← Times.time (i := i) (ρ := ρ)]; exact hh.time⟩,hh.eq⟩

theorem gradient_iff (h : ∀ r, 1 ≤ ρ r) :
    P.Gradient F b i (ρ,l,x) L ↔ HasFDerivAt ((P.assign i ρ h).value F b l) L x := by
  simp only [Gradient,bid_eq P F b i h]
end Depot

end STLC3
