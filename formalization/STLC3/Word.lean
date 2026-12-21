/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SignedFlow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- A finite list of vertex labels with durations depending on a parameter.
The labels and length are fixed even when durations vanish or fields coincide. -/
abbrev Word (m : ℕ) (E : Type*) := List (Label m × (E → ℝ))
variable {m : ℕ} {E H : Type*}

namespace Word

def time (w : Word m E) (y : E) : ℝ := (w.map (fun a => a.2 y)).sum

def Positive (w : Word m E) (y : E) := ∀ a ∈ w, 0 ≤ a.2 y

def play (w : Word m E) (y : E) : Signal m :=
  w.foldr (fun a z => (Signal.constant (corner a.1) (corner_cube _)).join z (a.2 y)) (Signal.still m)

def pull (w : Word m E) (g : H → E) : Word m H := w.map (fun a => (a.1, a.2 ∘ g))

def inv (w : Word m E) : Word m E :=
  w.reverse.map (fun a => (a.1, fun x => -a.2 x))

variable {w l : Word m E} {a : Label m × (E → ℝ)} {x : E}

@[simp] lemma time_nil (x : E) : time ([] : Word m E) x = 0 := rfl

@[simp] lemma time_cons : time (a :: w) x = a.2 x + w.time x := by simp [time]

@[simp] lemma time_append : time (w ++ l) x = w.time x + l.time x := by simp [time]

@[simp] lemma positive_cons : Positive (a :: w) x ↔ 0 ≤ a.2 x ∧ w.Positive x := by
  simp [Positive]

@[simp] lemma positive_append : Positive (w ++ l) x ↔ w.Positive x ∧ l.Positive x := by
  simp [Positive, or_imp, forall_and]

@[simp] lemma positive_pull {g : H → E} {y : H} :
    Positive (w.pull g) y ↔ w.Positive (g y) := by
  constructor
  · intro h a ha
    exact h _ (List.mem_map_of_mem ha)
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h b hb

@[simp] lemma time_pull {g : H → E} {y : H} :
    time (w.pull g) y = w.time (g y) := by simp [time, pull, Function.comp_def]

lemma inv_cons : inv (a :: w) = w.inv ++ [(a.1, fun x => -a.2 x)] := by simp [inv]

@[simp] lemma time_inv : w.inv.time x = -w.time x := by
  induction w with
  | nil => simp [inv]
  | cons a w ih => simp [inv_cons, ih, add_comm]

lemma Positive.time_nonneg (h : w.Positive x) : 0 ≤ w.time x := by
  apply List.sum_nonneg
  intro t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact h a ha

lemma play_first {r : ℝ} (hr : r ≤ a.2 x) :
    play (a :: w) x r = corner a.1 := by
  change (if r ≤ a.2 x then corner a.1 else w.play x (r-a.2 x)) = _
  rw [ite_eq_left hr]

lemma play_rest {r : ℝ} (hr : 0 < r) :
    play (a :: w) x (r + a.2 x) = w.play x r := by
  change (if r + a.2 x ≤ a.2 x then corner a.1 else w.play x (r+a.2 x-a.2 x)) = _
  rw [ite_eq_right (by linarith), add_sub_cancel_right]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def Based (w : Word m E) (x : E) := ∀ a ∈ w, AnalyticAt ℝ a.2 x ∧ a.2 x = 0

@[simp] lemma based_cons : Based (a :: w) x ↔
    (AnalyticAt ℝ a.2 x ∧ a.2 x = 0) ∧ w.Based x := by simp [Based]

@[simp] lemma based_append : Based (w ++ l) x ↔ w.Based x ∧ l.Based x := by
  simp [Based, or_imp, forall_and, and_and_and_comm]

lemma Based.pull {g : H → E} {y : H} (h : w.Based (g y)) (hg : AnalyticAt ℝ g y) :
    (w.pull g).Based y := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact ⟨(h _ ha).1.comp hg, (h _ ha).2⟩

lemma Based.inv (h : w.Based x) : w.inv.Based x := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  obtain ⟨h₁, h₂⟩ := h _ (List.mem_reverse.mp ha)
  exact ⟨h₁.neg, by simp [h₂]⟩

lemma Based.time (h : w.Based x) : AnalyticAt ℝ w.time x ∧ w.time x = 0 := by
  induction w with
  | nil => exact ⟨analyticAt_const, rfl⟩
  | cons a w ih =>
    obtain ⟨⟨ha, ha₀⟩, hw⟩ := based_cons.mp h
    obtain ⟨ht, ht₀⟩ := ih hw
    have he : Word.time (a :: w) = a.2 + Word.time w := funext (fun _ => time_cons)
    exact ⟨he.symm ▸ ha.add ht, by simp [ha₀, ht₀]⟩

end Word

namespace System
variable (X : System m)

/-- Iterate the signed analytic vertex flows in execution order. -/
def run (w : Word m E) (x : E) (a : State) : State :=
  w.foldl (fun q l => X.evolve (corner_cube l.1) (l.2 x) q) a

@[simp] lemma run_nil (x : E) (a : State) : X.run ([] : Word m E) x a = a := rfl

lemma run_cons (j : Label m × (E → ℝ)) (w : Word m E) (x : E) (a : State) :
    X.run (j :: w) x a = X.run w x (X.evolve (corner_cube j.1) (j.2 x) a) := rfl

lemma run_append (w l : Word m E) (x : E) (a : State) :
    X.run (w ++ l) x a = X.run l x (X.run w x a) := List.foldl_append

lemma run_pull (w : Word m E) (g : H → E) (y : H) (a : State) :
    X.run (w.pull g) y a = X.run w (g y) a := by
  induction w generalizing a with
  | nil => rfl
  | cons l w ih => exact ih _

end System
end STLC3
