/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameCompact

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Rel
variable {P : E × ℝ → Prop}

lemma upper (h : Rel P) : Rel (fun z : E × ℝ => z.2 ∈ upperBounds {r | P (z.1,r)}) := by
  have x := (Func.fst (E := E) (F := ℝ)).comp (Func.fst (F := ℝ))
  have y := (Func.snd (E := E) (F := ℝ)).comp (Func.fst (F := ℝ))
  have r := Func.snd (E := E × ℝ) (F := ℝ)
  exact ((h.comp (x.prod r)).imp (r.le y)).univ.congr fun _ => ⟨fun h _ => h _,fun h _ hr => h hr⟩

lemma lower (h : Rel P) : Rel (fun z : E × ℝ => z.2 ∈ lowerBounds {r | P (z.1,r)}) := by
  have x := (Func.fst (E := E) (F := ℝ)).comp (Func.fst (F := ℝ))
  have y := (Func.snd (E := E) (F := ℝ)).comp (Func.fst (F := ℝ))
  have r := Func.snd (E := E × ℝ) (F := ℝ)
  exact ((h.comp (x.prod r)).imp (y.le r)).univ.congr fun _ => ⟨fun h _ => h _,fun h _ hr => h hr⟩

lemma lub (h : Rel P) : Rel (fun z : E × ℝ => IsLUB {r | P (z.1,r)} z.2) :=
  h.upper.and h.upper.lower

lemma glb (h : Rel P) : Rel (fun z : E × ℝ => IsGLB {r | P (z.1,r)} z.2) :=
  h.lower.and h.lower.upper

lemma cases_value {Q : E → Prop} {R : E × ℝ → Prop} {f : E → ℝ}
    (h : Rel Q) (hR : Rel R) (he : ∀ x, Q x → ∀ r, f x = r ↔ R (x,r))
    (hn : ∀ x, ¬Q x → f x = 0) : Func f := by
  apply Func.of_graph
  have hh := h.comp (Func.fst (F := ℝ))
  apply ((hh.and hR).or (hh.neg.and ((Func.const 0).eq (Func.snd (E := E))))).congr
  rintro ⟨x,r⟩
  by_cases hx : Q x
  · simp [hx,he x hx]
  simp [hx,hn x hx]

/-- Suprema with the Mathlib real-valued defaults for empty and unbounded fibres. -/
theorem sup (h : Rel P) : Func (fun x => sSup {r | P (x,r)}) := by
  apply cases_value (h.ex.and h.upper.ex) h.lub
  · intro x hx r
    have ht := isLUB_csSup (s := {r | P (x,r)}) hx.1 hx.2
    exact ⟨fun he => he ▸ ht,fun hh => IsLUB.csSup_eq hh hx.1⟩
  intro x hx
  by_cases hn : {r | P (x,r)}.Nonempty
  · exact Real.sSup_of_not_bddAbove fun hb => hx ⟨hn,hb⟩
  rw [not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]

theorem inf (h : Rel P) : Func (fun x => sInf {r | P (x,r)}) := by
  apply cases_value (h.ex.and h.lower.ex) h.glb
  · intro x hx r
    have ht := isGLB_csInf (s := {r | P (x,r)}) hx.1 hx.2
    exact ⟨fun he => he ▸ ht,fun hh => IsGLB.csInf_eq hh hx.1⟩
  intro x hx
  by_cases hn : {r | P (x,r)}.Nonempty
  · exact Real.sInf_of_not_bddBelow fun hb => hx ⟨hn,hb⟩
  rw [not_nonempty_iff_eq_empty.mp hn,Real.sInf_empty]

end Rel
end Tame
end STLC3
