/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.KernelHessian
public import STLC3.Pairing
public import STLC3.BoundedWords
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


abbrev Times (n : ℕ) := Fin n → ℝ

namespace Times
variable {m n : ℕ} {X : System m} {B : X.Region} {δ : ℝ}
    {i : Fin n → Label m} {ρ t : Times n} {a : State}

def plan (i : Fin n → Label m) (ρ t : Times n) : Plan m :=
  List.ofFn (fun j => ((i j,ρ j),t j))

def endpoint (i : Fin n → Label m) (X : System m) (a : State) (t : Times n) :=
  X.run (slots i) t a

theorem represent (w : Plan m) :
    ∃ (i : Fin w.length → Label m) (ρ t : Times w.length), plan i ρ t = w := by
  refine ⟨fun j => (w.get j).1.1,fun j => (w.get j).1.2,fun j => (w.get j).2,?_⟩
  exact List.ofFn_get w

lemma layout : (plan i ρ t).layout = List.ofFn (fun j => (i j,ρ j)) := by
  rw [plan,Plan.layout,List.map_ofFn]
  rfl

lemma time : (plan i ρ t).time = ∑ j, t j := by
  simp only [plan,Plan.time,Plan.schedule,Word.time,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

lemma cost : (plan i ρ t).cost = ∑ j, ρ j * t j := by
  simp only [plan,Plan.cost,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

lemma finish : (plan i ρ t).finish X a = endpoint i X a t := by
  have hs : (plan i ρ t).schedule = (slots i).pull (fun _ : Unit => t) := by
    rw [plan,Plan.schedule,slots,Word.pull,List.map_ofFn,List.map_ofFn]
    rfl
  rw [Plan.finish,hs,System.run_pull]
  rfl

lemma positive : (plan i ρ t).Positive ↔ ∀ j, 0 ≤ t j := by
  simp [Plan.Positive,Plan.schedule,plan,Word.Positive,List.map_ofFn,List.mem_ofFn]

lemma cons (i : Fin (n+1) → Label m) (ρ t : Times (n+1)) :
    plan i ρ t = ((i 0,ρ 0),t 0) ::
      plan (fun j => i j.succ) (fun j => ρ j.succ) (fun j => t j.succ) := by
  rw [plan,List.ofFn_succ]
  rfl

lemma endpoint_cons (i : Fin (n+1) → Label m) (t : Times (n+1)) :
    endpoint i X a t = endpoint (fun j => i j.succ) X
      (X.evolve (corner_cube (i 0)) (t 0) a) (fun j => t j.succ) := by
  rw [← finish (ρ := 0),cons,Plan.finish_cons,finish]

lemma analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {q : E → State} {s : E → Times n} (hq : AnalyticAt ℝ q z)
    (hs : ∀ j, AnalyticAt ℝ (fun x => s x j) z)
    (h : (plan i ρ (s z)).Fits B δ (q z)) :
    AnalyticAt ℝ (fun x => endpoint i X (q x) (s x)) z := by
  induction n generalizing q with
  | zero => simpa [endpoint,slots,List.ofFn_zero] using hq
  | succ n ih =>
    rw [cons] at h
    have he := (h.chart.analytic (i 0) h.start h.duration).comp (f := fun x => (s x 0,q x))
      ((hs 0).prod hq)
    simp only [endpoint_cons]
    exact ih (q := fun x => X.evolve (corner_cube (i 0)) (s x 0) (q x))
      (s := fun x j => s x j.succ) he (fun j => hs j.succ) h.tail

lemma analytic_time (h : (plan i ρ t).Fits B δ a) :
    AnalyticAt ℝ (endpoint i X a) t :=
  analytic (s := id) analyticAt_const (fun j =>
    (ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ).analyticAt _) h

lemma analytic_pair (h : (plan i ρ t).Fits B δ a) :
    AnalyticAt ℝ (fun z : State × Times n => endpoint i X z.1 z.2) (a,t) :=
  analytic (s := Prod.snd) (analytic_fst _) (fun j =>
    ((ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ).analyticAt _).comp
      (f := Prod.snd) (analytic_snd _)) h

end Times
end STLC3
