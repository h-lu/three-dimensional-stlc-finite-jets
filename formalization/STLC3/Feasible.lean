/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameDerivative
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

abbrev Choice (n : ℕ) := (State × ℝ) × Times n
abbrev Query (n : ℕ) := Times n × ℝ × Plane

def allowed (P : Depot X) (i : Fin n → Label m) : Set (Choice n) :=
  P.S ×ˢ {t | slotTest i (P.T,t)}

lemma allowed_iff : (s,t) ∈ P.allowed i ↔
    s ∈ P.S ∧ (∀ k, 0 ≤ t k) ∧ (∑ k, t k) ≤ P.T := by
  simp [allowed,slotTest,Word.Positive,slots,List.mem_ofFn,Word.time,List.map_ofFn,List.sum_ofFn]

lemma allowed_compact (P : Depot X) (i : Fin n → Label m) : IsCompact (P.allowed i) :=
  P.compact.prod (slot_compact i P.T)

lemma allowed_rel (P : Depot X) (i : Fin n → Label m) : Rel (· ∈ P.allowed i) :=
  (P.tame.comp Func.fst).and ((slot_rel i).comp ((Func.const P.T).prod Func.snd))

lemma fits (h : (s,t) ∈ P.allowed i) (ρ : Times n) :
    (plan i ρ t).Fits P.B P.δ s.1 := by
  obtain ⟨hs,hp,ht⟩ := allowed_iff.mp h
  rw [← time (i := i) (ρ := ρ)] at ht
  exact ⟨P.chart,positive.mpr hp,ht.trans P.small,(add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ht P.B.Mpos.le)).trans (P.size _ hs)⟩

def result (i : Fin n → Label m) (X : System m) (o : Choice n) :=
  endpoint i X o.1.1 o.2

lemma result_analytic (P : Depot X) (i : Fin n → Label m) :
    ∀ o ∈ P.allowed i, AnalyticAt ℝ (result i X) o := by
  rintro ⟨s,t⟩ ho
  exact (analytic_pair (fits ho 0)).comp_of_eq
    ((((analytic_fst _).comp (analytic_fst (s,t))).prod (analytic_snd _))) rfl

def amount (F : Frame) (X : System m) (b : ℝ≥0) (i : Fin n → Label m)
    (q : Query n) (o : Choice n) :=
  F.objective b q.2.1 q.2.2 ((plan i q.1 o.2).record X o.1)

lemma amount_formula (F : Frame) (X : System m) (b : ℝ≥0) (i : Fin n → Label m)
    (q : Query n) (o : Choice n) :
    amount F X b i q o = F.Z (result i X o) + b*‖q.2.2-F.P (result i X o)‖ +
      q.2.1*(∑ k, q.1 k * o.2 k) := by
  simp only [amount,Frame.objective,Plan.record,Times.finish,Times.cost,result]

lemma outcome (P : Depot X) (i : Fin n → Label m) :
    ∃ g, Func g ∧ ∀ o ∈ P.allowed i, result i X o = g o := by
  obtain ⟨g,hg,hg'⟩ := near_compact (P.allowed_compact i) (P.result_analytic i)
  exact ⟨g,hg,fun _ h => (hg' _ h).self_of_nhds⟩

lemma cost_model (P : Depot X) (F : Frame) (b : ℝ≥0) (i : Fin n → Label m) :
    ∃ g : Query n × Choice n → ℝ, Func g ∧
      ∀ q, ∀ o ∈ P.allowed i, amount F X b i q o = g (q,o) := by
  obtain ⟨g,hg,he⟩ := P.outcome i
  have hx := Func.fst (E := Query n) (F := Choice n)
  have hy := Func.snd (E := Query n) (F := Choice n)
  have hz := hg.comp hy
  have h₁ := (Func.linear F.Z).comp hz
  have h₂ := (Func.snd.comp (Func.snd.comp hx)).sub ((Func.linear F.P).comp hz)
  have h₃ := Func.sum (fun k => ((Func.fst.comp hx).coord k).mul ((Func.snd.comp hy).coord k))
  refine ⟨_,(h₁.add ((Func.const (b:ℝ)).mul h₂.norm)).add
    ((Func.fst.comp (Func.snd.comp hx)).mul h₃),?_⟩
  intro q o ho
  rw [amount_formula,he _ ho]

end Depot

end STLC3
